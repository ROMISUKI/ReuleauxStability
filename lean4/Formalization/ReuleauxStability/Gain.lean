import Formalization.ReuleauxStability.Spread

/-! A quantitative necessity estimate in Theorem 3.1. Work directly
with the integrated residuals, allowing unequal sector masses. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
variable {μ ν ξ : Measure ℝ} {x z : ℝ}

lemma potential_bounds (h : μ ≤ box L) (hx : x ∈ sector) :
    -E μ ≤ v μ x-A x*E μ ∧ v μ x-A x*E μ ≤ E μ-dev μ x := by
  have i : Integrable (G x) μ := integrable_sector h (by unfold G; fun_prop)
  have j := integrable_sector h continuous_wt
  have k : Integrable (fun s => |x-s| * wt s) μ := integrable_sector h (by fun_prop)
  rw [E_integral,v,dev,← integral_const_mul,← integral_sub i (j.const_mul _),
    ← integral_neg,← integral_sub j k]
  constructor
  · apply integral_mono_ae j.neg (i.sub (j.const_mul _))
    filter_upwards [ae_sector h] with s hs
    exact (abs_le.mp (G_residual hs hx)).1
  · apply integral_mono_ae (i.sub (j.const_mul _)) (j.sub k)
    filter_upwards [ae_inner h] with s hs
    have p := mul_pos S_pos (w_pos hs)
    have a := mul_le_mul_of_nonneg_right (residual_coarse hs hx).2 p.le
    rw [residual,U,sub_mul,div_mul_cancel₀ _ p.ne',sub_mul,one_mul] at a
    exact a

lemma same_gain (h : μ ≤ box L) (m : IsMinOn (dev μ) sector z) :
    Fits (v μ) 0 0 (E μ-dev μ z/4) := by
  apply local_fit
  intro x hx
  obtain ⟨i,j⟩ := potential_bounds h hx
  have p := dev_nn h z
  have q : dev μ z ≤ dev μ x := m hx
  apply abs_le.mpr
  constructor
  · linarith only [i,mul_le_mul_of_nonneg_right (A_lower hx) p]
  · linarith only [j,p,q,mul_le_mul_of_nonneg_right (A_coarse x) p]

lemma joint_side {u v X Y f r : ℝ} (hx : x ∈ sector) (hv : 0 ≤ v)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (bX : X ≤ 2*v) (bY : Y ≤ 2*v)
    (hr : 0 ≤ r) (tri : X ≤ r+x*v)
    (lo : -u ≤ f-A x*u) (hi : f-A x*u ≤ u-r) :
    |f-(a x*(u-v+(Y-X)/8)-b x*(-u))| ≤ u+v-(X+Y)/16 := by
  let t := v-(Y-X)/8
  have p : v*3/4 ≤ t := by unfold t; linarith
  have nn : 0 ≤ t := by linarith
  rw [show f-(a x*(u-v+(Y-X)/8)-b x*(-u)) = f-A x*u+a x*t by unfold t A; ring]
  have e : t = v-(Y-X)/8 := rfl
  apply abs_le.mpr
  constructor
  · linarith only [lo,hv,bX,bY,mul_nonneg (a_bounds hx).1 nn]
  · linarith only [hi,e,hr,hX,hY,tri,mul_le_mul_of_nonneg_right (a_drop hx).1 nn,
      mul_le_mul_of_nonneg_left p hx.1]

def charge (μ ν : Measure ℝ) (z T : ℝ) := dev μ z*E ν/T

lemma charge_bounds (h : μ ≤ box L) (k : ν ≤ box L) (hz : z ∈ sector) {T : ℝ}
    (p : 0 < T) (a : E μ ≤ T) (b : E ν ≤ T) :
    0 ≤ charge μ ν z T ∧ charge μ ν z T ≤ 2*E μ ∧ charge μ ν z T ≤ 2*E ν ∧
    ∀ x, charge μ ν z T ≤ dev μ x+|z-x| * E ν := by
  have u := E_nn h
  have v := E_nn k
  have r := dev_nn h z
  have l := dev_le h hz
  unfold charge
  refine ⟨by positivity,(div_le_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_,fun x => ?_⟩
  · exact mul_le_mul l b v (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right (show dev μ z ≤ 2*T by linarith) v]
  · rw [div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right (dev_triangle h z x).1 v,
      mul_le_mul_of_nonneg_left b (dev_nn h x),
      mul_le_mul_of_nonneg_left a (mul_nonneg (abs_nonneg (z-x)) v)]

lemma joint_gain (h : μ ≤ box L) (k : ξ ≤ box L) {T : ℝ}
    (p : 0 < T) (c : E μ ≤ T) (d : E ξ ≤ T) :
    Fits (v μ) 0 (v ξ)
      (E μ+E ξ-(charge μ ξ 0 T+charge ξ μ L T)/16) := by
  obtain ⟨a₁,a₂,a₃,q⟩ := charge_bounds h k zero_mem p c d
  obtain ⟨b₁,b₂,b₃,r⟩ := charge_bounds k h L_mem p d c
  have u := E_nn h
  have t := E_nn k
  let z := E μ-E ξ+(charge ξ μ L T-charge μ ξ 0 T)/8
  refine ⟨z,-E μ,E ξ,?_,?_,?_⟩
  · intro x hx
    have m := q x
    rw [zero_sub,abs_neg,abs_of_nonneg hx.1] at m
    exact joint_side hx t a₁ b₁ a₃ b₂ (dev_nn h x) m
      (potential_bounds h hx).1 (potential_bounds h hx).2
  · intro x hx
    rw [Pi.zero_apply,mul_neg,show (0:ℝ)-(- (a x*E μ)-b x*E ξ) = a x*E μ+b x*E ξ by ring,
      abs_of_nonneg (add_nonneg (mul_nonneg (a_bounds hx).1 u) (mul_nonneg (b_bounds hx).1 t))]
    have l := A_coarse x
    unfold A at l
    rcases le_total (E μ) (E ξ) with m|m
    · linarith only [a₂,b₃,u,mul_le_mul_of_nonneg_right l u,
        mul_le_mul_of_nonneg_right (b_bounds hx).2 (sub_nonneg.mpr m)]
    · linarith only [a₃,b₂,t,mul_le_mul_of_nonneg_right l t,
        mul_le_mul_of_nonneg_right (a_bounds hx).2 (sub_nonneg.mpr m)]
  · intro x hx
    have m := r x
    rw [abs_of_nonneg (flip_mem hx).1] at m
    have lo := potential_bounds k hx
    rw [← A_flip x] at lo
    have e := joint_side (flip_mem hx) u b₁ a₁ b₃ a₂ (dev_nn k x) m lo.1 lo.2
    rw [a_flip,b_flip,add_comm (E ξ),add_comm (charge ξ μ L T)] at e
    rw [show a x*E ξ - b x*z = b x*(E ξ-E μ+(charge μ ξ 0 T-charge ξ μ L T)/8) -
      a x*(-E ξ) by unfold z; ring]
    exact e

def fitGap (μ ν ξ : Measure ℝ) := total μ ν ξ-D (v μ) (v ν) (v ξ)

lemma D_cycle (f g h : ℝ → ℝ) : D g h f = D f g h := by
  unfold D
  congr 1
  ext e
  exact ⟨fun a => Fits.rotate (Fits.rotate a),fun a => Fits.rotate a⟩

lemma gap_cycle (μ ν ξ : Measure ℝ) : fitGap ν ξ μ = fitGap μ ν ξ := by
  rw [fitGap,fitGap,total_rotate,D_cycle]

lemma gap_nn (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) : 0 ≤ fitGap μ ν ξ :=
  sub_nonneg.mpr ((green_bound h k l).trans_eq (total_eq _ _ _).symm)

lemma solo_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    ∃ z ∈ sector, dev μ z ≤ 4*fitGap μ ν ξ := by
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMinOn ⟨_,zero_mem⟩ (dev_cont h)
  have b := (((same_gain h m).add (integrated_fit k).rotate.rotate).add
    (integrated_fit l).rotate).bound
  simp only [zero_add,add_zero] at b
  refine ⟨z,hz,?_⟩
  unfold fitGap total
  unfold E at *
  linarith

lemma joint_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    {T : ℝ} (p : 0 < T) (a : E μ ≤ T) (b : E ξ ≤ T) :
    charge μ ξ 0 T+charge ξ μ L T ≤ 16*fitGap μ ν ξ := by
  have r := ((joint_gain h l p a b).add (integrated_fit k).rotate.rotate).bound
  simp only [zero_add,add_zero] at r
  unfold fitGap total
  unfold E at *
  linarith

lemma heavy_cost (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (p : 0 < E μ) (a : E ν ≤ E μ) (b : E ξ ≤ E μ) :
    leastCost μ ν ξ ≤ 44*fitGap μ ν ξ := by
  obtain ⟨z,hz,g⟩ := solo_bound h k l
  have r := joint_bound h k l p le_rfl b
  have t := joint_bound k l h p a le_rfl
  rw [gap_cycle] at t
  unfold charge at r t
  rw [mul_div_cancel_right₀ _ p.ne'] at r t
  have i := (dev_triangle h L z).2
  have j := (dev_triangle h 0 z).2
  rw [abs_of_nonneg (flip_mem hz).1] at i
  rw [zero_sub,abs_neg,abs_of_nonneg hz.1] at j
  have u : (L-z)*E ν ≤ dev μ L*E ν/E μ + dev μ z := by
    rw [← sub_le_iff_le_add,le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right i (E_nn k),mul_le_mul_of_nonneg_left a (dev_nn h z)]
  have v : z*E ξ ≤ dev μ 0*E ξ/E μ + dev μ z := by
    rw [← sub_le_iff_le_add,le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right j (E_nn l),mul_le_mul_of_nonneg_left b (dev_nn h z)]
  obtain ⟨_,_,_,m⟩ := chart_min h k l
  apply (min_le_left _ _).trans ((m z hz).trans ((cost_walk h k l hz).1.trans ?_))
  unfold walk
  linarith only [g,r,t,u,v]

theorem concentration_necessary (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (p : 0 < total μ ν ξ) : leastCost μ ν ξ ≤ 44*fitGap μ ν ξ := by
  unfold total at p
  rcases le_total (E ν) (E μ) with a|a
  · rcases le_total (E ξ) (E μ) with b|b
    · exact heavy_cost h k l (by linarith) a b
    · have e := heavy_cost l h k (by linarith) b (a.trans b)
      rwa [← least_rotate ξ μ ν,← gap_cycle ξ μ ν] at e
  · rcases le_total (E ξ) (E ν) with b|b
    · have e := heavy_cost k l h (by linarith) b a
      rwa [least_rotate,gap_cycle] at e
    · have e := heavy_cost l h k (by linarith) (a.trans b) b
      rwa [← least_rotate ξ μ ν,← gap_cycle ξ μ ν] at e

end Reuleaux
