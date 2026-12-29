import Formalization.ReuleauxStability.Saturation

/-! Densities in the rescaled outward variable. Radon–Nikodym derivatives
are taken on the positive half-line, with the measure extended by zero
past the half-sector. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real Filter

abbrev rayVolume : Measure ℝ := volume.restrict (Ioi 0)
def outward (μ : Measure ℝ) (s x : ℝ) := (μ.rnDeriv rayVolume (s*x)).toReal
def step (t : ℝ) := (Iic t).indicator (1 : ℝ → ℝ)

variable {μ : Measure ℝ} {s : ℝ}

lemma half_ray (h : Half μ) : μ ≤ rayVolume :=
  h.trans (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)

lemma outward_integrable (h : Half μ) (p : 0 < s) : Integrable (outward μ s) rayVolume := by
  have := cap_finite h
  apply (integrableOn_Ioi_comp_mul_left_iff (fun x => (μ.rnDeriv rayVolume x).toReal) 0 p).mpr
  rw [mul_zero]
  change Integrable (fun x => (μ.rnDeriv rayVolume x).toReal) rayVolume
  simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff
    (half_ray h).absolutelyContinuous).mpr (integrable_const (1:ℝ))

lemma outward_mass (h : Half μ) (p : 0 < s) :
    (∫ x, |outward μ s x| ∂rayVolume) = mass μ/s := by
  have := cap_finite h
  simp only [outward,abs_of_nonneg ENNReal.toReal_nonneg]
  rw [rayVolume,integral_comp_mul_left_Ioi (fun x => (μ.rnDeriv rayVolume x).toReal) 0 p,
    mul_zero,smul_eq_mul,Measure.integral_toReal_rnDeriv (half_ray h).absolutelyContinuous,
    mass,div_eq_inv_mul]

lemma outward_moment (h : Half μ) (p : 0 < s) :
    (∫ x, x*outward μ s x ∂rayVolume) = P μ/s^2 := by
  have := cap_finite h
  have e := integral_comp_mul_left_Ioi
    (fun x => (μ.rnDeriv rayVolume x).toReal*x) 0 p
  rw [mul_zero,smul_eq_mul,integral_toReal_rnDeriv_mul (half_ray h).absolutelyContinuous,← P] at e
  have a : s * (∫ x, x*outward μ s x ∂rayVolume) = s⁻¹*P μ := by
    rw [← integral_const_mul,← e]
    apply integral_congr_ae
    filter_upwards with x
    unfold outward
    ring
  apply mul_left_cancel₀ p.ne'
  rw [a]; field_simp

lemma step_integrable (s : ℝ) : Integrable (step s) rayVolume := by
  rw [step,integrable_indicator_iff measurableSet_Iic,IntegrableOn,rayVolume,
    Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
  exact integrable_const _

lemma outward_error (h : Half μ) (p : 0 < s) :
    (∫ x, |outward μ s x-step 1 x| ∂rayVolume) = discrepancy μ s/s := by
  have := cap_finite h
  let q := fun x => (μ.rnDeriv rayVolume x).toReal
  have qp : Integrable q rayVolume := by
    simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff
      (half_ray h).absolutelyContinuous).mpr (integrable_const (1:ℝ))
  have i : Integrable (fun x => |q x-step s x|) rayVolume := (qp.sub (step_integrable s)).abs
  have e : (∫ x in Iic s, |q x-step s x| ∂rayVolume) = s-mass (core μ s) := by
    have m := setIntegral_toReal_rnDeriv_mul (half_ray h).absolutelyContinuous
      (f:=fun _ => (1:ℝ)) (s:=Iic s) measurableSet_Iic
    simp only [mul_one,setIntegral_const,smul_eq_mul] at m
    have c : IntegrableOn (fun _ => (1:ℝ)) (Iic s) rayVolume :=
      (integrable_indicator_iff measurableSet_Iic).mp (step_integrable s)
    have a : rayVolume.real (Iic s) = s := by
      rw [rayVolume,measureReal_def,Measure.restrict_apply measurableSet_Iic,Iic_inter_Ioi,
        Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal p.le]
    rw [integral_congr_ae (g:=fun x => 1-q x) (by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le (half_ray h))] with x hx u
      have l : q x ≤ 1 := by
        simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top (show μ.rnDeriv rayVolume x ≤ 1 from u)
      rw [step,indicator_of_mem hx,Pi.one_apply,abs_of_nonpos (by linarith : q x - 1 ≤ 0)]
      ring),integral_sub c qp.integrableOn,setIntegral_const,smul_eq_mul,mul_one,a,
      mass,core,measureReal_restrict_apply_univ]
    exact congrArg (s - ·) m
  have b : (∫ x in (Iic s)ᶜ, |q x-step s x| ∂rayVolume) = mass (outside μ s) := by
    have m := setIntegral_toReal_rnDeriv_mul (half_ray h).absolutelyContinuous
      (f:=fun _ => (1:ℝ)) (s:=(Iic s)ᶜ) measurableSet_Iic.compl
    simp only [mul_one,setIntegral_const,smul_eq_mul] at m
    rw [mass,outside,measureReal_restrict_apply_univ,← m]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
    rw [step,indicator_of_notMem hx,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  have l := integral_comp_mul_left_Ioi (fun x => |q x-step s x|) 0 p
  rw [mul_zero,smul_eq_mul,← integral_add_compl measurableSet_Iic i,e,b] at l
  rw [discrepancy,div_eq_inv_mul,← l]
  apply integral_congr_ae
  filter_upwards with x
  have u : s*x ∈ Iic s ↔ x ∈ Iic (1:ℝ) := by
    simp only [mem_Iic,mul_le_iff_le_one_right p]
  simp only [outward,q,step,indicator,u,Pi.one_apply]

end Reuleaux
