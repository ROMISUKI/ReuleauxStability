import Formalization.ReuleauxStability.WeakLayers

/-! Fixed-radius truncation before and after the change of variable.
The statements below require neither a matching equation nor tightness. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} {s R : ℝ} {g : ℝ → ℝ}

lemma ray_eq : halfLine = rayVolume := Measure.restrict_congr_set Ioi_ae_eq_Ici.symm

lemma Capped.domination (h : Capped g) : distribution g ≤ rayVolume := by
  rw [distribution,ray_eq]
  exact (withDensity_mono (g:=1) (h.2.mono fun _ a => ENNReal.ofReal_le_one.mpr a.2)).trans_eq
    withDensity_one

lemma ray_cut (h : μ ≤ rayVolume) (R : ℝ) : core μ R ≤ box R := by
  apply (Measure.restrict_mono_measure h (Iic R)).trans_eq
  rw [rayVolume,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]

lemma ray_pow (R : ℝ) (n : ℕ) : Integrable ((Iic R).indicator (fun x : ℝ => x^n)) rayVolume := by
  rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,rayVolume,
    Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
  exact ((show Continuous (fun x : ℝ => x^n) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma Capped.integral (h : Capped g) (f : ℝ → ℝ) :
    (∫ x, f x ∂distribution g) = ∫ x, f x*g x ∂rayVolume := by
  rw [distribution,ray_eq,integral_withDensity_eq_integral_toReal_smul₀
    h.1.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [h.2] with x hx
  rw [ENNReal.toReal_ofReal hx.1,smul_eq_mul,mul_comm]

lemma outward_power (h : Half μ) (p : 0 < s) (R : ℝ) (n : ℕ) :
    (∫ x, (Iic R).indicator (fun t : ℝ => t^n) x*outward μ s x ∂rayVolume) =
      (∫ x, x^n ∂core μ (R*s))/s^(n+1) := by
  have := cap_finite h
  have e := integral_comp_mul_left_Ioi (fun x =>
    (μ.rnDeriv rayVolume x).toReal * (Iic (R*s)).indicator (fun t => t^n) x) 0 p
  rw [mul_zero,smul_eq_mul,integral_toReal_rnDeriv_mul (half_ray h).absolutelyContinuous,
    integral_indicator measurableSet_Iic] at e
  have a : s^n * (∫ x, (Iic R).indicator (fun t : ℝ => t^n) x*outward μ s x ∂rayVolume) =
      s⁻¹*(∫ x, x^n ∂core μ (R*s)) := by
    rw [← integral_const_mul,core,← e]
    apply integral_congr_ae
    filter_upwards with x
    have hx : s*x ∈ Iic (R*s) ↔ x ∈ Iic R := by
      rw [mem_Iic,mem_Iic,mul_comm s,mul_le_mul_iff_left₀ p]
    simp only [outward,indicator,hx,mul_pow]
    split <;> ring
  apply mul_left_cancel₀ (pow_ne_zero n p.ne')
  rw [a,pow_succ]
  field_simp

structure LocalLayer (μ : ℕ → Measure ℝ) (s : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  half : ∀ᶠ n in atTop, Half (μ n)
  scale : Tendsto s atTop (𝓝[>] 0)
  weak : WeakStar (fun n => outward (μ n) (s n)) g

variable {ν : ℕ → Measure ℝ} {r : ℕ → ℝ}

lemma LocalLayer.power (h : LocalLayer ν r g) (R : ℝ) (n : ℕ) :
    Tendsto (fun i => (∫ x, x^n ∂core (ν i) (R*r i))/r i^(n+1)) atTop
      (𝓝 (∫ x, x^n ∂core (distribution g) R)) := by
  have a := h.weak.2 _ (ray_pow R n)
  rw [← h.weak.1.integral,integral_indicator measurableSet_Iic] at a
  exact a.congr' ((h.half.and (scale_range h.scale)).mono fun _ z =>
    outward_power z.1 z.2.1 R n)

lemma LocalLayer.mass_limit (h : LocalLayer ν r g) (R : ℝ) :
    Tendsto (fun i => mass (core (ν i) (R*r i))/r i) atTop (𝓝 (mass (core (distribution g) R))) := by
  simpa only [pow_zero,integral_const,smul_eq_mul,mul_one,zero_add,pow_one,mass] using h.power R 0

lemma LocalLayer.P_limit (h : LocalLayer ν r g) (R : ℝ) :
    Tendsto (fun i => P (core (ν i) (R*r i))/r i^2) atTop (𝓝 (P (core (distribution g) R))) := by
  simpa only [pow_one,P] using h.power R 1

lemma LocalLayer.J_limit (h : LocalLayer ν r g) (R : ℝ) :
    Tendsto (fun i => J (core (ν i) (R*r i))/r i^3) atTop (𝓝 (J (core (distribution g) R))) :=
  h.power R 2

lemma scaled_inside (t : Tendsto r atTop (𝓝[>] 0)) (p : 0 ≤ R) :
    ∀ᶠ i in atTop, 0 < r i ∧ R*r i ∈ halfSector ∧ R*r i ≤ 1/8 := by
  have b := (tendsto_nhds_of_tendsto_nhdsWithin t).const_mul R
  rw [mul_zero] at b
  filter_upwards [scale_range t,b.eventually (Iio_mem_nhds (half_pos L_pos)),
    b.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/8))] with i a u v
  exact ⟨a.1,⟨mul_nonneg p a.1.le,le_of_lt u⟩,le_of_lt v⟩

end Reuleaux
