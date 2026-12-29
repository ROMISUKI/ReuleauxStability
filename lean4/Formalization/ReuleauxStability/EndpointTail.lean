import Formalization.ReuleauxStability.AngularTails
import Formalization.ReuleauxStability.InradiusLimits
import Formalization.ReuleauxStability.GreenRecovery

/-! §6. The tail of the sharp pentagon at the excluded radius factor 1. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

variable {s t : ℝ} {K : ℝ → Body} {u : ℝ → ℝ} {m : ℝ}

lemma rev_right_strip (h : s ∈ sector) : rev (box s) = rightStrip s := by
  apply green_injective (rev_cap (box_cap h)) (right_cap h)
  exact fun x _ => by rw [rev_v,right_value h.1]

theorem split_measures (h : s ∈ sector) :
    μ₀ (splitBody s) = box s ∧ μ₁ (splitBody s) = ends (compensate s) ∧
    μ₂ (splitBody s) = rev (box s) := by
  rw [rev_right_strip h]
  exact (split_data h).measures (box_cap h) (ends_cap (compensation h).1.2) (right_cap h)

lemma core_box_of_le (e : t ≤ s) : core (box s) t = box t := by
  rw [core,box,Measure.restrict_restrict measurableSet_Iic,
    show Iic t ∩ Ioc 0 s = Ioc 0 t by
      ext x
      exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,a.2.trans e⟩⟩]

lemma core_eq_of_cap {μ : Measure ℝ} (h : μ ≤ box s) (e : s ≤ t) : core μ t = μ :=
  Measure.restrict_eq_self_of_ae_mem ((ae_cap h).mono fun _ q => q.2.trans e)

lemma scale_limit (d₀ : Tendsto (fun s => d (K s)/s^2) (𝓝[>] 0) (𝓝 (1/2))) :
    Tendsto (fun s => distanceScale (K s)/s) (𝓝[>] 0) (𝓝 1) := by
  have q := (d₀.const_mul 2).sqrt
  rw [show (2:ℝ)*(1/2)=1 by norm_num,sqrt_one] at q
  apply q.congr'
  filter_upwards [split_range] with s h
  rw [← mul_div_assoc,sqrt_div (by exact mul_nonneg (by norm_num) (d_nonneg _)),sqrt_sq h.1.le]
  rfl

lemma tail_limit (w : ∀ᶠ s in 𝓝[>] (0:ℝ), UnitWidth (K s))
    (b : Tendsto (fun s => sectorMass (K s)/s^2) (𝓝[>] 0) (𝓝 kappa))
    (l : Tendsto u (𝓝[>] 0) (𝓝 0))
    (e : Tendsto (fun s => tailWeight (K s) (u s)/s^3) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun s => tailEvent (K s) 0 (u s)/s) (𝓝[>] 0) (𝓝 (m/kappa)) := by
  apply (e.div b kappa_pos.ne').congr'
  filter_upwards [w,l.eventually (Iio_mem_nhds L_pos),split_range] with s h y hs
  rw [(switch_tails h y).1,tailFraction,Pi.div_apply,div_div_div_comm,
    pow_succ _ 2,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.1.ne')]

lemma scaled_box_weight (p : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ u s)
    (t : Tendsto (fun s => u s/s) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun s => (W (box (u s))-kappa*(u s)^2/2)/s^3) (𝓝[>] 0) (𝓝 (-m^3/6)) := by
  have a : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have l := t.mul right_zero
    rw [mul_zero] at l
    exact l.congr' (split_range.mono fun _ h => div_mul_cancel₀ _ h.1.ne')
  have i := (t.pow 3).neg.div_const 6
  have j := (((t.pow 4).mul right_zero).const_mul 7)
  rw [mul_zero,mul_zero] at j
  have l := i.sub j
  have r := i.add j
  rw [sub_zero] at l
  rw [add_zero] at r
  apply l.squeeze' r
  all_goals
    filter_upwards [p,a.eventually (Iio_mem_nhds L_pos),a.eventually (Iio_mem_nhds zero_lt_one),
      split_range] with s h y z hs
    obtain ⟨c,d⟩ := abs_le.mp (box_weight_expansion ⟨h,le_of_lt y⟩ (le_of_lt z))
    have q := hs.1
    field_simp
    linarith

lemma split_scale_drop :
    Tendsto (fun s => (s^2-distanceScale (splitBody s)^2)/s^3)
      (𝓝[>] 0) (𝓝 (1+kappa)) := by
  obtain ⟨C,_,c⟩ := split_distance_expansion
  apply remainder_limit (C:=2*C)
  filter_upwards [split_range] with s h
  have p := h.1
  rw [distanceScale,sq_sqrt (mul_nonneg (by norm_num) (d_nonneg _)),
    div_sub' (pow_ne_zero 3 p.ne'),abs_div,abs_of_pos (pow_pos p 3),div_le_iff₀ (pow_pos p 3)]
  obtain ⟨i,j⟩ := abs_le.mp (c s h.2.1 h.2.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem split_scale_gap :
    Tendsto (fun s => (s-distanceScale (splitBody s))/s^2)
      (𝓝[>] 0) (𝓝 ((1+kappa)/2)) := by
  have l := (scale_limit split_distance_limit).const_add 1
  rw [one_add_one_eq_two] at l
  apply (split_scale_drop.div l (by norm_num)).congr'
  filter_upwards [split_range] with s h
  have p := h.1
  have q : 0 < s+distanceScale (splitBody s) := add_pos_of_pos_of_nonneg p (sqrt_nonneg _)
  rw [Pi.div_apply,one_add_div p.ne',sq_sub_sq]
  field_simp

theorem split_endpoint_tail :
    Tendsto (fun s => tailEvent (splitBody s) 0 (√(2*d (splitBody s)))/s)
      (𝓝[>] 0) (𝓝 (1+kappa)) := by
  have u := scale_limit split_distance_limit
  have l := u.mul right_zero
  rw [mul_zero] at l
  have t : Tendsto (fun s => distanceScale (splitBody s)) (𝓝[>] 0) (𝓝 0) :=
    l.congr' (split_range.mono fun _ h => div_mul_cancel₀ _ h.1.ne')
  have a : Tendsto (fun s => (sectorMass (splitBody s)-kappa*s^2)/s^3)
      (𝓝[>] 0) (𝓝 (-(1:ℝ)/3)) := by
    apply remainder_limit (C:=12)
    filter_upwards [split_range] with s h
    rw [div_sub' (pow_ne_zero 3 h.1.ne'),abs_div,abs_of_pos (pow_pos h.1 3),
      div_le_iff₀ (pow_pos h.1 3)]
    rw [show 12*s*s^3=12*s^4 by ring]
    convert split_mass_expansion h.2.1 h.2.2 using 2
    ring
  have b := scaled_box_weight (u:=fun s => distanceScale (splitBody s))
    (Eventually.of_forall fun _ => sqrt_nonneg _) u
  have z := (a.sub (b.const_mul 2)).add (split_scale_drop.const_mul kappa)
  rw [show -1/3-2*(-(1:ℝ)^3/6)+kappa*(1+kappa) = kappa*(1+kappa) by ring] at z
  rw [← mul_div_cancel_left₀ (1+kappa) kappa_pos.ne']
  apply tail_limit (Eventually.of_forall split_width) split_mass_limit t
  apply z.congr'
  filter_upwards [split_range,split_scale_gap.eventually
    (Ioi_mem_nhds (by linarith [kappa_pos] : 0 < (1+kappa)/2))] with s h i
  have j := (lt_div_iff₀ (pow_pos h.1 2)).mp (show 0 < _ from i)
  have m : distanceScale (splitBody s) ≤ s := by linarith
  have r := tail_split (split_width s) (distanceScale (splitBody s))
  obtain ⟨x,_,y⟩ := split_measures h.2.1
  rw [incident,x,y,rev_rev,core_box_of_le m] at r
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← add_div]
  exact congrArg (· /s^3) (by linarith only [r])

end Reuleaux
