import Formalization.ReuleauxStability.StripComparison

/-! The separate expansions in (closure) and (sharparea), with
explicit fourth-order bounds. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {s : ℝ}

lemma compensation_sum (h : s ∈ sector) :
    compensate s + W (box (compensate s)) = capHeight s/S := by
  have q := comp_mem h
  rw [← (compensation h).2,W]
  change compensate s + (∫ t, A t - 1 ∂box (compensate s)) = _
  rw [integral_sub (integrable_sector (box_cap q) continuous_A) (integrable_const _),
    integral_const,smul_eq_mul,← mass,mass_box q.1]
  ring

theorem compensation_expansion (h : s ∈ sector) (u : s ≤ 1) :
    |compensate s - s^2/(2*S)| ≤ 2*s^4 := by
  have e := compensation_sum h
  have i := (abs_le.mp (height_taylor h.1 u)).1
  have j := (capHeight_bounds h).2
  have w := W_nonneg (box_cap (comp_mem h))
  have b : W (box (compensate s)) ≤ s^4/2 := (box_weight_le (comp_mem h)).trans
    (by linarith only [pow_le_pow_left₀ (comp_mem h).1 (comp_bound h) 2])
  have a : s^4/S ≤ 3*s^4/2 := by
    rw [div_le_iff₀ S_pos]
    linarith only [mul_le_mul_of_nonneg_left S_lower.le (show 0 ≤ s^4 by positivity),
      show 0 ≤ s^4 by positivity]
  rw [← div_div]
  apply abs_le.mpr
  constructor
  · have l := div_le_div_of_nonneg_right i S_pos.le
    rw [sub_div,neg_div] at l
    linarith
  linarith only [div_le_div_of_nonneg_right j S_pos.le,w,e,show 0 ≤ s^4 by positivity]

lemma box_interaction_expansion (h : s ∈ sector) :
    |interaction (box s)-s^3/3| ≤ s^4 := by
  have a := box_cap h
  obtain ⟨p,i,_⟩ := box_moments h.1
  have l := interaction_lower a
  have u := interaction_I a
  rw [p,i] at l
  rw [i] at u
  exact abs_le.mpr ⟨by linarith [show 0 ≤ s^4 by positivity],
    by linarith [show 0 ≤ s^4 by positivity]⟩

theorem split_loss_expansion (h : s ∈ sector) :
    |loss (splitBody s)-2*s^3/3| ≤ 3*s^4 := by
  have a := ends_cap (compensation h).1.2
  obtain ⟨l,u⟩ := abs_le.mp (box_interaction_expansion h)
  rw [split_loss h]
  exact abs_le.mpr ⟨by linarith [interaction_nonneg a,show 0 ≤ s^4 by positivity],
    by linarith [interaction_le a,far_weight h]⟩

theorem split_mass_expansion (h : s ∈ sector) (u : s ≤ 1) :
    |sectorMass (splitBody s)-(kappa*s^2-s^3/3)| ≤ 12*s^4 := by
  have e := area_excess (split_width s) (split_data h).2.1
  change excess (splitBody s) = sectorMass (splitBody s)-loss (splitBody s) at e
  obtain ⟨a,b⟩ := abs_le.mp (split_area_expansion h u)
  obtain ⟨c,d⟩ := abs_le.mp (split_loss_expansion h)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem box_weight_expansion (h : s ∈ sector) (u : s ≤ 1) :
    |W (box s)-(kappa*s^2/2-s^3/6)| ≤ 7*s^4 := by
  obtain ⟨a,b⟩ := abs_le.mp (split_mass_expansion h u)
  rw [split_mass h] at a b
  have i := W_nonneg (ends_cap (compensation h).1.2)
  exact abs_le.mpr ⟨by linarith [far_weight h],by linarith [far_weight h]⟩

theorem split_mass_limit :
    Tendsto (fun s => sectorMass (splitBody s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
  apply remainder_limit (C:=13)
  filter_upwards [split_range] with s hs
  obtain ⟨a,b⟩ := abs_le.mp (split_mass_expansion hs.2.1 hs.2.2)
  have p := hs.1
  rw [div_sub' (pow_ne_zero 2 p.ne'),abs_div,abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
  have q := pow_le_pow_of_le_one p.le hs.2.2 (by decide : 3 ≤ 4)
  exact abs_le.mpr ⟨by linarith [pow_pos p 3],by linarith [pow_pos p 3]⟩

theorem pentagon_ratio :
    Tendsto (fun t => (leading-excess (competitor t)/d (competitor t))/√t)
      (𝓝[>] 0) (𝓝 beta) := by
  apply sharp_competitor.2.2.congr'
  filter_upwards [parameter_spec,self_mem_nhdsWithin] with t h ht
  have p : 0 < t := ht
  rw [h.2,pow_succ _ 2,sq_sqrt p.le]
  field_simp

end Reuleaux
