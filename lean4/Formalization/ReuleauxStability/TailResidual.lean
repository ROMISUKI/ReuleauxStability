import Formalization.ReuleauxStability.TailWeight

/-! Pointwise savings in a fit of an incident sector. An observation
well before the end of the strip loses a fixed fraction of the mass
still ahead of it. The same estimate detects a distant tail. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real Filter

variable {μ : Measure ℝ} {s t x y r δ η : ℝ}

def saving (μ : Measure ℝ) (x : ℝ) := (1+A x)*E μ-v μ x

lemma saving_nn (h : μ ≤ box L) (hx : x ∈ sector) : 0 ≤ saving μ x := by
  unfold saving
  linarith only [(potential_bounds h hx).2,dev_nn h x]

lemma saving_split (h : μ ≤ box L) (s x : ℝ) :
    saving (core μ s) x+saving (outside μ s) x = saving μ x := by
  have i : core μ s ≤ box L := Measure.restrict_le_self.trans h
  have a := congrFun (add_v i (outside_cap h s)) x
  have b : core μ s+outside μ s = μ := Measure.restrict_add_restrict_compl measurableSet_Iic
  rw [b,Pi.add_apply] at a
  unfold saving E
  rw [a,← core_add h s]
  ring

lemma saving_mono (k : μ ≤ box L) {ν : Measure ℝ} (e : ν ≤ μ) (hx : x ∈ sector) :
    saving ν x ≤ saving μ x := by
  have := cap_finite (e.trans k)
  have i := (sub_cap e k).trans k
  have a := congrFun (add_v i (e.trans k)) x
  have b := add_W i (e.trans k)
  rw [Measure.sub_add_cancel_of_le e,Pi.add_apply] at a
  rw [Measure.sub_add_cancel_of_le e] at b
  have y := saving_nn i hx
  unfold saving E at y ⊢
  rw [b,a]
  linarith only [y]

lemma saving_distant (h : μ ≤ box L) (hx : x ∈ sector) (p : 0 ≤ s)
    (a : 0 < η) (b : η ≤ 1/4) (c : (1+2*η)*s ≤ t) (l : x ≤ (1+η)*s) :
    η/4*W (outside μ t) ≤ saving (outside μ t) x := by
  have i := outside_cap h t
  have j := integrable_sector i continuous_w
  have k := integrable_sector i (show Continuous (G x) by unfold G; fun_prop)
  rw [saving,E,← mul_assoc,W,v,← integral_const_mul,← integral_const_mul,
    ← integral_sub (j.const_mul _) k]
  apply integral_mono_ae (j.const_mul _) ((j.const_mul _).sub k)
  filter_upwards [ae_inner i,ae_restrict_mem (μ:=μ) (measurableSet_Iic (a:=t)).compl] with y h₁ h₂
  have d : t ≤ y := (lt_of_not_ge h₂).le
  have n : η/2*y ≤ y-x := by
    have e : 0 ≤ 1-η/2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left (c.trans d) e,l,
      mul_le_mul_of_nonneg_right b (mul_nonneg a.le p),mul_nonneg a.le p]
  have m : x ≤ y := by linarith [mul_nonneg a.le h₁.1.le]
  have z : y/2 ∈ sector := ⟨by linarith [h₁.1],by linarith [h₁.1,h₁.2]⟩
  have u := sine_growth L_mem (x:=x-y/2) (y:=y/2)
    (by linarith [hx.1,z.2]) z.2 (by linarith)
  rw [cos_L] at u
  have r : residual y x ≤ 1-η/2 := by
    rw [residual_left h₁ m,div_le_iff₀ (show 0 < sin (y/2) by linarith [sin_lower z,h₁.1])]
    linarith only [u,n,mul_le_mul_of_nonneg_left (sin_le z.1) a.le]
  have v := mul_pos S_pos (w_pos h₁)
  rw [residual,U,sub_le_iff_le_add,div_le_iff₀ v] at r
  simp only [Pi.sub_apply]
  linarith only [r,mul_le_mul_of_nonneg_right S_lower.le (mul_nonneg a.le (w_pos h₁).le),
    mul_nonneg a.le (w_pos h₁).le]

lemma saving_early (h : μ ≤ box L) (hx : x ∈ sector) (p : s ∈ halfSector)
    (a : 0 < δ) (b : δ ≤ 1/4) (l : x ≤ (1-δ)*s)
    (m : (1-δ/4)*s ≤ mass (core μ s)) : δ^2*s^2/128 ≤ saving μ x := by
  let t := (1-δ/2)*s
  have k : Half (core μ s) := (cap_restrict h s).trans
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl p.2) le_rfl)
  have z := mul_nonneg a.le p.1
  have v : 0 ≤ t := mul_nonneg (by linarith) p.1
  have c := cut_at k (show t ∈ halfSector from ⟨v,by unfold t; linarith [p.2]⟩)
  have u : mass (core (core μ s) t) ≤ t := by
    rcases lt_or_ge 0 (mass (core (core μ s) t)) with r|r
    · exact mass_le_cap c.core r
    exact r.trans v
  have w : δ*s/4 ≤ mass (outside (core μ s) t) := by
    unfold t at *
    linarith only [c.mass_eq,m,u]
  have e : δ*s/2 ≤ t-x := by unfold t; linarith
  have r := c.reserve hx (by linarith)
  have g := saving_mono h (show outside (core μ s) t ≤ μ by
    exact Measure.restrict_le_self.trans Measure.restrict_le_self) hx
  unfold saving at g ⊢
  linarith only [r,g,mul_le_mul e w (by linarith) (by linarith)]

lemma saving_core (h : μ ≤ box L) (hx : x ∈ sector) (p : s ∈ halfSector) :
    (1-a x+b x)*E (core μ s)-S/3*s^3 ≤ saving (core μ s) x := by
  have i : core μ s ≤ box L := Measure.restrict_le_self.trans h
  have k := v_major i hx
  rw [sine_height i] at k
  have a₁ := mul_le_mul_of_nonneg_left
    (height_upper (μ:=core μ s) (cap_restrict h s) p) (mul_nonneg (a_bounds hx).1 S_pos.le)
  rw [saving,A,E]
  linarith only [k,a₁,mul_le_of_le_one_left (mul_nonneg S_pos.le (pow_nonneg p.1 3)) (a_bounds hx).2]

lemma core_cost (h : μ ≤ box L) (p : s ∈ halfSector) :
    E (core μ s) ≤ s^2/4 := by
  have i := box_cap (half_sector p)
  have l : W (core μ s) ≤ W (box s) := integral_mono_measure (cap_restrict h s)
    ((ae_sector i).mono fun _ y => w_nonneg y) (integrable_sector i continuous_w)
  apply (mul_le_mul_of_nonneg_left (l.trans (box_cost p).2) S_pos.le).trans_eq
  rw [kappa]; have := S_pos; field_simp
  ring

end Reuleaux
