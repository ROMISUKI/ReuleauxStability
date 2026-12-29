import Formalization.ReuleauxStability.Strips

/-! Values and self-interaction of the Green potential of an end strip. -/
noncomputable section
namespace Reuleaux
open Set Real MeasureTheory

variable {s x t : ℝ}

lemma a_formula (x : ℝ) : a x = cos x-kappa*sin x := by
  rw [cos_a,sin_b,kappa]
  have := S_pos
  field_simp
  ring

lemma box_before (hs : s ∈ sector) (hx : x ∈ sector) (le : x ≤ s) :
    v (box s) x = sin x*(sin s-kappa*capHeight s) - capHeight x := by
  have e := (ray_diag (box_cap hs) hx).2
  rw [innerRay,integral_a hs.1,arcH,H_harmonic hx,
    intervalIntegral.integral_of_le hx.1,box,Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc le_rfl le),← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,integral_sin,cos_zero] at e
  rw [show capHeight x = 1-cos x from rfl]
  linarith

lemma box_before' (hs : s ∈ sector) (hx : x ∈ sector) (le : x ≤ s) :
    v (box s) x = a x * capHeight s - capHeight (s-x) := by
  rw [box_before hs hx le,a_formula]
  unfold capHeight
  rw [cos_sub]
  ring

lemma box_after (hs : s ∈ sector) (le : s ≤ x) :
    v (box s) x = a x * capHeight s := by
  have e : EqOn (G x) (fun t => sin t * a x) (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact fun _ ht => G_right (ht.2.trans le)
  rw [v,box,← intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_congr e,
    intervalIntegral.integral_mul_const,integral_sin,cos_zero,capHeight,mul_comm]

lemma right_value (p : 0 ≤ s) (x : ℝ) : v (rightStrip s) x = v (box s) (L-x) := by
  rw [v,right_integral p,v]
  simp_rw [show ∀ t, G x (L-t) = G (L-x) t from fun t => by
    simpa only [sub_sub_cancel] using G_flip (L-x) t]

lemma ends_value (hs : s ∈ sector) (x : ℝ) :
    v (ends s) x = v (box s) x + v (box s) (L-x) := by
  have c : Continuous (G x) := by unfold G; fun_prop
  rw [← right_value hs.1,v,ends,integral_add_measure (integrable_sector (box_cap hs) c)
    (integrable_sector (right_cap hs) c)]
  rfl

lemma right_interaction (p : 0 ≤ s) : interaction (rightStrip s) = interaction (box s) := by
  rw [interaction,right_integral p]
  simp only [right_value p,sub_sub_cancel,interaction]

lemma box_interaction (hs : s ∈ sector) :
    interaction (box s) = capHeight s*(sin s-kappa*capHeight s) + sin s - s := by
  have e : EqOn (v (box s)) (fun x => sin x*(sin s-kappa*capHeight s) - (1-cos x))
      (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact fun x hx => box_before hs ⟨hx.1,hx.2.trans hs.2⟩ hx.2
  have i : IntervalIntegrable (fun x => sin x*(sin s-kappa*capHeight s)) volume 0 s :=
    (continuous_sin.mul continuous_const).intervalIntegrable _ _
  have j := continuous_cos.intervalIntegrable (μ:=volume) 0 s
  rw [interaction,show (∫ x, v (box s) x ∂box s) = ∫ x in (0:ℝ)..s, v (box s) x from
    (intervalIntegral.integral_of_le hs.1).symm,intervalIntegral.integral_congr e,
    intervalIntegral.integral_sub i (intervalIntegrable_const.sub j),
    intervalIntegral.integral_sub intervalIntegrable_const j,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_mul_const,integral_sin,integral_cos,cos_zero,sin_zero]
  unfold capHeight
  ring

lemma split_mass (hs : s ∈ sector) :
    sectorMass (splitBody s) = 2*W (box s)+W (ends (compensate s)) := by
  rw [((split_data hs).identities (box_cap hs) (ends_cap (compensation hs).1.2)
    (right_cap hs)).1,M,right_weight hs.1]
  ring

lemma split_loss (hs : s ∈ sector) :
    loss (splitBody s) = 2*interaction (box s)+interaction (ends (compensate s)) := by
  rw [((split_data hs).identities (box_cap hs) (ends_cap (compensation hs).1.2)
    (right_cap hs)).2.1,Q,right_interaction hs.1]
  ring

lemma far_weight (hs : s ∈ sector) : W (ends (compensate s)) ≤ s^4 := by
  rw [ends_weight (comp_mem hs)]
  linarith [box_weight_le (comp_mem hs),
    pow_le_pow_left₀ (comp_mem hs).1 (comp_bound hs) 2]

lemma split_close (hs : s ∈ sector) (le : s ≤ 1) : dist (splitBody s) triangle ≤ 4*s^2 := by
  have m : sectorMass (splitBody s) ≤ 2*s^2 := by
    rw [split_mass hs]
    linarith [far_weight hs,box_weight_le hs,pow_le_pow_of_le_one hs.1 le (by decide : 2 ≤ 4)]
  exact (matched_dist_bound (split_width s) (split_data hs).2.1).trans
    ((mul_le_mul (by linarith [S_upper] : 1+S ≤ 2) m
      (sectorMass_nonneg (split_width s)) (by norm_num)).trans_eq (by ring))

lemma split_excess (hs : s ∈ sector) :
    |excess (splitBody s) - 2*capHeight s*(kappa - sin s + kappa*capHeight s)| ≤ s^4 := by
  have e := (matched_slope (split_width s) (split_data hs).2.1).2.1
  rw [e,split_mass hs,split_loss hs,box_weight hs,box_interaction hs]
  have c := ends_cap (compensation hs).1.2
  exact abs_le.mpr ⟨by linarith [interaction_le c,show 0 ≤ s^4 by positivity],
    by linarith [interaction_nonneg c,far_weight hs]⟩

end Reuleaux
