import Formalization.ReuleauxStability.Quantile

/-! §4–5. Moments and the ordered-pair representation of the interaction. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter

def P (μ : Measure ℝ) := ∫ x, x ∂μ
def J (μ : Measure ℝ) := ∫ x, x ^ 2 ∂μ
def I (μ : Measure ℝ) := ∫ z : ℝ × ℝ, min z.1 z.2 ∂μ.prod μ

variable {μ : Measure ℝ} {X m : ℝ}

lemma ordered_min_integral {r : ℝ → ℝ} (hr : Monotone r) (hm : 0 ≤ m) :
    (∫ z : ℝ × ℝ, min (r z.1) (r z.2) ∂(box m).prod (box m)) =
    ∫ t in (0:ℝ)..m, 2 * (m - t) * r t := by
  let D := {z : ℝ × ℝ | z.1 < z.2}
  let f := D.indicator (fun z => r z.1)
  have ir : Integrable r (box m) := (hr.intervalIntegrable (μ := volume) (a:=0) (b:=m)).1
  have fi : Integrable f ((box m).prod (box m)) :=
    (ir.comp_fst (box m)).indicator (measurableSet_lt measurable_fst measurable_snd)
  have diag : ∀ᵐ z : ℝ × ℝ ∂(box m).prod (box m), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    change ∀ᵐ y ∂box m, x ≠ y
    rw [ae_iff]
    simp only [not_not, show {y | x = y} = {x} by ext; simp [eq_comm], measure_singleton]
  have split : (fun z : ℝ × ℝ => min (r z.1) (r z.2)) =ᵐ[(box m).prod (box m)]
      (fun z => f z + f z.swap) := by
    filter_upwards [diag] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [f,D,h,h.asymm,min_eq_left (hr h.le)]
    · simp [f,D,h,h.asymm,min_eq_right (hr h.le)]
  have tri : (∫ z, f z ∂(box m).prod (box m)) = ∫ x in (0:ℝ)..m, (m-x)*r x := by
    rw [integral_prod f fi, intervalIntegral.integral_of_le hm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (∫ y, (Ioi x).indicator (fun _ => r x) y ∂box m) = _
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      box, measureReal_def, Measure.restrict_apply measurableSet_Ioi,
      inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr hx.1.le,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
  have fs : Integrable (fun z => f z.swap) ((box m).prod (box m)) := fi.swap
  rw [integral_congr_ae split, integral_add fi fs, integral_prod_swap f, tri,
    ← two_mul, ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

lemma Transport.moment (T : Transport μ m X) (hm : 0 ≤ m) :
    P μ = m^2/2 + ∫ t in (0:ℝ)..m, T.r t - t := by
  have ir : IntervalIntegrable T.r volume 0 m := T.mono.intervalIntegrable
  have it : IntervalIntegrable (fun x => x) volume 0 m := continuous_id.intervalIntegrable _ _
  conv_lhs => rw [← T.push]
  unfold P
  rw [integral_map T.mono.measurable.aemeasurable (by fun_prop),
      intervalIntegral.integral_sub ir it, integral_id, intervalIntegral.integral_of_le hm]
  ring

lemma Transport.interaction (T : Transport μ m X) (hm : 0 ≤ m) :
    I μ = ∫ t in (0:ℝ)..m, 2 * (m-t) * T.r t := by
  conv_lhs => rw [← T.push]
  unfold I
  rw [Measure.map_prod_map _ _ T.mono.measurable T.mono.measurable,
    integral_map (T.mono.measurable.prodMap T.mono.measurable).aemeasurable (by fun_prop)]
  exact ordered_min_integral T.mono hm

lemma Transport.second (T : Transport μ m X) (hm : 0 ≤ m) :
    J μ = ∫ t in (0:ℝ)..m, T.r t ^ 2 := by
  conv_lhs => rw [← T.push]
  unfold J
  rw [integral_map T.mono.measurable.aemeasurable (by fun_prop),
    intervalIntegral.integral_of_le hm]

lemma Transport.total (T : Transport μ m X) (hm : 0 ≤ m) :
    I μ + J μ / 2 = energy m (fun t => T.r t - t) := by
  have ir : IntervalIntegrable T.r volume 0 m := T.mono.intervalIntegrable
  have isq : MonotoneOn (fun t => T.r t ^ 2 / 2) (uIcc 0 m) := by
    rw [uIcc_of_le hm]
    intro x hx y _ hxy
    have h0 := (T.cap x hx).1
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hx.1]) (T.mono hxy) 2) (by norm_num)
  rw [T.interaction hm, T.second hm, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add
      (ir.continuousOn_mul (g := fun t => 2*(m-t)) (by fun_prop)) isq.intervalIntegrable]
  simp [energy]

lemma Transport.rigid (T : Transport μ m X) (hm : 0 ≤ m)
    (h : (∫ t in (0:ℝ)..m, T.r t - t) = 0) : μ = box m := by
  have h0 : 0 ≤ᵐ[box m] (fun t => T.r t - t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (T.cap t (Ioc_subset_Icc_self ht)).1
  have hi : Integrable (fun t => T.r t - t) (box m) :=
    ((T.mono.intervalIntegrable (μ := volume) (a:=0) (b:=m)).sub
      (continuous_id.intervalIntegrable 0 m)).1
  rw [intervalIntegral.integral_of_le hm] at h
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hi).mp h
  have e : T.r =ᵐ[box m] id := by
    filter_upwards [hz] with t ht
    exact sub_eq_zero.mp ht
  rw [← T.push, Measure.map_congr e, Measure.map_id]

def Transport.trivial (m : ℝ) : Transport (box m) m m where
  r := id
  mono := monotone_id
  cap := by simp
  shift := by simp [monotoneOn_const]
  push := Measure.map_id

lemma box_moments (hm : 0 ≤ m) :
    P (box m) = m^2/2 ∧ I (box m) = m^3/3 ∧ J (box m) = m^3/3 := by
  have h₁ := (Transport.trivial m).moment hm
  have h₂ := (Transport.trivial m).interaction hm
  have h₃ := (Transport.trivial m).second hm
  simp only [Transport.trivial, id_eq, sub_self, intervalIntegral.integral_zero,
    add_zero, integral_pow] at h₁ h₂ h₃
  refine ⟨h₁, h₂.trans ?_, by norm_num at h₃; exact h₃⟩
  have e : (fun t : ℝ => 2*(m-t)*t) = fun t => (2*m)*t-2*t^2 := by
    ext; ring
  rw [e, intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => 2*m*t) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun t : ℝ => 2*t^2) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

end Reuleaux
