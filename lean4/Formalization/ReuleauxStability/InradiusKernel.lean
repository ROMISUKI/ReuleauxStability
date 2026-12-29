import Formalization.ReuleauxStability.Strips

/-! §7. The center of an inscribed disk can be tested by the angular
support. A one-sided tent estimate controls the drop from the midpoint
of any sector, including kernels with poles near a switch. -/
noncomputable section
namespace Reuleaux
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace

def diskRadii (K : Body) := {r : ℝ | 0 ≤ r ∧ ∃ p : ℂ, closedBall p r ⊆ (K : Set ℂ)}
def inradius (K : Body) := sSup (diskRadii K)

variable {K : Body} {p : ℂ} {r x s : ℝ} {μ : Measure ℝ}

lemma inball_iff_support (hr : 0 ≤ r) :
    closedBall p r ⊆ (K : Set ℂ) ↔ ∀ x, r ≤ angular K x-harmonic p x := by
  constructor
  · intro a x
    have b : p + r • normal x ∈ closedBall p r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,normal_norm,
        Real.norm_eq_abs,abs_of_nonneg hr,mul_one]
    have e := inner_le_supp (K:=K) (a b) (normal x)
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,normal_norm,one_pow,mul_one] at e
    rw [angular,harmonic]
    exact le_sub_iff_add_le'.mpr e
  intro a z hz
  apply (mem_iff_support K).mpr
  intro u hu
  have e := a u.arg
  rw [angular,harmonic,normal_arg hu] at e
  have b := real_inner_le_norm u (z-p)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm] at b
  linarith only [e,b,mem_closedBall.mp hz]

lemma disk_zero (K : Body) : 0 ∈ diskRadii K := by
  obtain ⟨p,h⟩ := K.nonempty
  exact ⟨le_rfl,p,by simpa using h⟩

lemma harmonic_bound (p : ℂ) (x : ℝ) : |harmonic p x| ≤ ‖p‖ := by
  simpa only [harmonic,normal_norm,one_mul] using abs_real_inner_le_norm (normal x) p

lemma harmonic_diff (p : ℂ) (z x y : ℝ) :
    |harmonic p (z+x)-harmonic p (z+y)| ≤ |x-y| * ‖p‖ := by
  rw [harmonic,harmonic,← inner_sub_left]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg p)
  simpa only [add_sub_add_left_eq_sub,Real.norm_eq_abs] using normal_chord (z+x) (z+y)

lemma harmonic_turn (p : ℂ) (z x : ℝ) : harmonic (normal z*p) (x+z) = harmonic p x := by
  rw [harmonic,harmonic,normal_add,mul_comm (normal x),Complex.inner,Complex.inner,map_mul]
  have r : normal z * starRingEnd ℂ (normal z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,normal_norm]; norm_num
  rw [show normal z*p*(starRingEnd ℂ (normal z)*starRingEnd ℂ (normal x)) =
    normal z * starRingEnd ℂ (normal z)*(p*starRingEnd ℂ (normal x)) by ring,r,one_mul]

lemma harmonic_relation (p : ℂ) (x : ℝ) :
    harmonic p (2*L+x) = harmonic p (L+x)-harmonic p x := by
  rw [harmonic,harmonic,harmonic,normal_add,normal_add,twoL,sub_mul,one_mul,inner_sub_left]

lemma midpoint_drop_left (hx : x ∈ sector) (hs : s ∈ sector) (u : x ≤ L/2) :
    (1-2*|x-L/2|)*G (L/2) s ≤ G x s := by
  have e := (abs_le.mp (abs_sin_sub_sin_le x (L/2))).1
  rw [sin_half] at e
  apply (mul_le_mul_of_nonneg_right (show 1-2*|x-L/2| ≤ 2*sin x by linarith)
    (G_nonneg half_mem hs)).trans
  rcases le_total x s with a|a
  · have b := G_major hs half_mem
    rw [G_comm,sin_half] at b
    rw [G_left a]
    linarith only [mul_le_mul_of_nonneg_left b (sin_nonneg hx)]
  have b := sin_mono hx half_mem u
  rw [sin_half] at b
  apply (mul_le_of_le_one_left (G_nonneg half_mem hs) (by linarith)).trans
  rw [G_right (a.trans u),G_right a]
  exact mul_le_mul_of_nonneg_left (a_anti hx half_mem u) (sin_nonneg hs)

lemma midpoint_drop (a : μ ≤ box L) (hx : x ∈ sector) :
    (1-2*|x-L/2|)*v μ (L/2) ≤ v μ x := by
  rw [v,v,← integral_const_mul]
  apply integral_mono_ae (integrable_sector a (by unfold G; fun_prop))
    (integrable_sector a (by unfold G; fun_prop))
  filter_upwards [ae_sector a] with s hs
  rcases le_total x (L/2) with u|u
  · exact midpoint_drop_left hx hs u
  have b := midpoint_drop_left (flip_mem hx) (flip_mem hs) (by linarith)
  have i : G (L/2) (L-s) = G (L/2) s := by
    simpa only [show L-L/2=L/2 by ring] using G_flip (L/2) s
  rw [G_flip,i,show L-x-L/2= -(x-L/2) by ring,abs_neg] at b
  exact b

lemma H_mid_bound : H (L/2) ≤ 9/20 := by
  rw [H_weight half_mem,A_half]
  have e : 11/10 ≤ 1/S := by
    rw [le_div_iff₀ S_pos]
    nlinarith [S_sq,sq_nonneg (S-9/10)]
  linarith

lemma H_growth (hx : x ∈ sector) : H (L/2)+|x-L/2|^2/8 ≤ H x := by
  have t : |x-L/2| ∈ sector :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1,L_pos],by linarith [hx.2,L_pos]⟩⟩
  have l := (capHeight_bounds t).1
  rw [capHeight,cos_abs,← A_cos] at l
  rw [H_weight half_mem,H_weight hx,A_half]
  apply le_of_mul_le_mul_left _ S_pos
  linarith only [l,mul_le_of_le_one_left (sq_nonneg |x-L/2|) S_upper.le,
    mul_div_cancel₀ (1:ℝ) S_pos.ne']

lemma small_v (a : μ ≤ box L) {m : ℝ} (l : W μ ≤ m) (hx : x ∈ sector) :
    v μ x ∈ Icc 0 (2*m) :=
  ⟨v_nonneg a hx,(v_bound a hx).trans (mul_le_mul (by linarith [S_upper]) l (W_nonneg a)
    (by norm_num))⟩

lemma inball_sector (a : μ ≤ box L) {m z u : ℝ} (l : W μ ≤ m) (b : ‖p‖ ≤ 8*m)
    (c : u ≤ 2*m) (e : harmonic p (z+L/2) = v μ (L/2)-u) (hx : x ∈ sector) :
    let r := H (L/2)+u-1024*m^2
    H x+v μ x-harmonic p (z+x) ∈ Icc r (1-r) := by
  have j := (small_v a l half_mem).2
  have k := mul_le_mul_of_nonneg_left j (abs_nonneg (x-L/2))
  have i := (abs_le.mp ((harmonic_diff p z x (L/2)).trans
    (mul_le_mul_of_nonneg_left b (abs_nonneg _)))).2
  dsimp only
  constructor
  · linarith only [e,k,i,H_growth hx,midpoint_drop a hx,sq_nonneg (|x-L/2|-48*m),sq_nonneg m]
  have d := (abs_le.mp ((harmonic_bound p (z+x)).trans b)).1
  linarith only [d,H_weight hx,A_lower hx,(small_v a l hx).2,H_mid_bound,c,
    sq_nonneg (32*m-3/16)]

end Reuleaux
