import Formalization.ReuleauxStability.Invisible

/-! Exact drop in the second coefficient caused by the third layer. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {c s : ℝ}

lemma third_mass (h : ExtraData (box s) (middleSize c s) s) :
    mass (third c s) = 2*balanceLength (need (box s) (middleSize c s)) + c*s^3 := by
  let t := balanceLength (need (box s) (middleSize c s))
  have a : t ∈ sector := half_sector h.inside
  have i := cap_finite (box_cap a)
  have j := cap_finite (right_cap a)
  have k := cap_finite (ends_cap h.inside.2)
  have l := cap_finite (band_cap h.mid.2)
  have e : mass (rightStrip t) = t := by
    rw [mass,rightStrip,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      sub_sub_cancel,max_eq_left a.1]
  have f : mass (band (L/2) (middleSize c s)) = c*s^3 := by
    rw [mass,band,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      max_eq_left (by linarith [h.mid.1]),middleSize]
    ring
  change (ends t + band (L/2) (middleSize c s)).real univ = 2*t+c*s^3
  rw [measureReal_add_apply,ends,measureReal_add_apply,← mass,← mass,← mass,mass_box a.1,e,f,two_mul]

theorem third_interaction_bound (p : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ interaction (third c s) ∧
      interaction (third c s) ≤ C*s^5 := by
  have q := invisibleCost_pos p
  refine ⟨2*(invisibleCost c+1)*(4+c),by positivity,?_⟩
  filter_upwards [split_range,invisible_data p,(third_limit p).eventually
    (Iio_mem_nhds (lt_add_one (invisibleCost c)))] with s a h b
  rw [div_lt_iff₀ (pow_pos a.1 3)] at b
  have u : third c s ≤ box L := h.other
  have m : mass (third c s) ≤ (4+c)*s^2 := by
    rw [third_mass h]
    linarith only [h.length.1.2,mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one a.1.le a.2.2 (by decide : 2 ≤ 3)) p.le]
  refine ⟨interaction_nonneg u,(interaction_mass_bound u).trans ?_⟩
  have i := mul_le_mul (by linarith [S_upper] : 1+S ≤ 2) b.le (W_nonneg u) (by norm_num)
  exact (mul_le_mul i m measureReal_nonneg
    (mul_nonneg (by norm_num) ((W_nonneg u).trans b.le))).trans_eq (by ring)

lemma invisible_loss (p : 0 < c) :
    Tendsto (fun s => loss (invisibleBody c s)/s^3) (𝓝[>] 0) (𝓝 (2/3)) := by
  obtain ⟨C,r,b⟩ := third_interaction_bound p
  apply remainder_limit (C:=2+C)
  filter_upwards [split_range,invisible_data p,b] with s u h k
  have e : loss (invisibleBody c s) = 2*interaction (box s) + interaction (third c s) := by
    unfold invisibleBody extension third
    rw [(h.realizes.identities h.cap h.other (rev_cap h.cap)).2.1,Q,rev_interaction h.cap]
    ring
  rw [e,div_sub' (pow_ne_zero 3 u.1.ne'),abs_div,abs_of_pos (pow_pos u.1 3),
    div_le_iff₀ (pow_pos u.1 3)]
  obtain ⟨a,d⟩ := abs_le.mp (box_interaction_expansion u.2.1)
  apply abs_le.mpr
  constructor
  · linarith only [a,k.1,mul_nonneg r.le (show 0 ≤ s^4 by positivity)]
  linarith only [d,k.2,mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one u.1.le u.2.2 (by decide : 4 ≤ 5)) r.le]

lemma invisible_deficit (p : 0 < c) :
    Tendsto (fun s => (leading*d (invisibleBody c s)-excess (invisibleBody c s))/s^3)
      (𝓝[>] 0) (𝓝 (gamma-invisibleCost c)) := by
  obtain ⟨C,_,e⟩ := invisible_distance p
  have l : Tendsto (fun s => (d (invisibleBody c s)-s^2/2)/s^3)
      (𝓝[>] 0) (𝓝 (-(1+kappa)/2)) := by
    apply remainder_limit (C:=C)
    filter_upwards [split_range,e] with s q i
    rw [div_sub' (pow_ne_zero 3 q.1.ne'),abs_div,abs_of_pos (pow_pos q.1 3),
      div_le_iff₀ (pow_pos q.1 3),show C*s*s^3=C*s^4 by ring]
    convert i using 2
    ring
  have w := scaled_box_weight (split_range.mono fun _ q => q.1.le) scaled_self
  have y := (((l.const_mul leading).sub ((invisible_family p).change.add
    (w.const_mul 2))).add (invisible_loss p))
  rw [leading_eq,show 2*kappa*(-(1+kappa)/2) - (invisibleCost c+2*(-1^3/6)) + 2/3 =
    gamma-invisibleCost c by rw [← gamma_identity]; ring] at y
  apply y.congr'
  filter_upwards [(invisible_family p).small.good] with s h
  change UnitWidth (invisibleBody c s) ∧ Nodes (invisibleBody c s) ∧ _ at h
  rw [(matched_slope h.1 h.2.1).2.1,leading_eq]
  unfold invisibleBody
  ring

theorem invisible_gain (p : 0 < c) :
    Tendsto (fun s => gain (invisibleBody c s)) (𝓝[>] 0)
      (𝓝 (beta-(√2)^3*invisibleCost c)) := by
  have e : (gamma-invisibleCost c)/(√(1/2))^3 = beta-(√2)^3*invisibleCost c := by
    rw [sqrt_div (by norm_num),sqrt_one,beta]
    have : 0 < √2 := by positivity
    field_simp
  rw [← e]
  have d₀ : Tendsto (fun s => d (invisibleBody c s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) :=
    (invisible_family p).distance
  apply ((invisible_deficit p).div (d₀.sqrt.pow 3) (by positivity)).congr'
  filter_upwards [split_range] with s u
  simp only [Pi.div_apply,sqrt_div (d_nonneg _),sqrt_sq u.1.le,div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 3 u.1.ne'),gain]

theorem invisible_tail (p : 0 < c) {R : ℝ} (h : 1 < R) :
    Tendsto (fun s => tailEvent (invisibleBody c s) 0 (R*√(2*d (invisibleBody c s)))/s)
      (𝓝[>] 0) (𝓝 (invisibleCost c/kappa)) :=
  (invisible_family p).tail_at ((invisible_family p).outer h |>.mono fun _ a =>
    core_eq_of_cap le_rfl a)

end Reuleaux
