import Formalization.ReuleauxStability.LayerTightness

/-! The interaction is the integral of the square of the mass to the
right of a moving cut. This reduces convergence on the unbounded square
to one-dimensional dominated convergence. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} {ν : ℕ → Measure ℝ} {r : ℕ → ℝ} {g : ℝ → ℝ} {s : ℝ}

lemma energy_formula [IsFiniteMeasure μ] (h : μ ≤ rayVolume)
    (i : Integrable (fun x => x) μ) :
    I μ = ∫ t, mass (outside μ t)^2 ∂rayVolume := by
  have j : Integrable (fun z : ℝ × ℝ => min z.1 z.2) (μ.prod μ) :=
    (i.comp_fst μ).inf (i.comp_snd μ)
  have a : ∀ᵐ x ∂μ, 0 ≤ x := ae_mono h ((ae_restrict_mem measurableSet_Ioi).mono fun _ e => le_of_lt e)
  have b : ∀ᵐ z ∂μ.prod μ, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ici.prod measurableSet_Ici)).mpr
      (a.mono fun _ e => a.mono fun _ f => ⟨e,f⟩)
  rw [I,j.integral_eq_integral_meas_lt (b.mono fun _ e => le_min e.1 e.2)]
  apply integral_congr_ae
  filter_upwards with t
  have e : {z : ℝ × ℝ | t < min z.1 z.2} = (Iic t)ᶜ ×ˢ (Iic t)ᶜ := by
    ext z
    simp [lt_min_iff]
  rw [e,measureReal_prod_prod,sq,mass,outside,measureReal_restrict_apply_univ]

lemma energy_scale (h : Half μ) (p : 0 < s) :
    I μ/s^3 = ∫ t, (mass (outside μ (t*s))/s)^2 ∂rayVolume := by
  have := cap_finite h
  have e := integral_comp_mul_left_Ioi (fun t => mass (outside μ t)^2) 0 p
  rw [mul_zero,smul_eq_mul] at e
  rw [energy_formula (half_ray h) (integrable_sector (half_cap h) continuous_id)]
  simp_rw [show ∀ t : ℝ, (mass (outside μ (t*s))/s)^2 = mass (outside μ (s*t))^2/s^2
    from fun t => by rw [mul_comm t,div_pow],integral_div]
  rw [rayVolume,e]
  field_simp

def energyBound (t : ℝ) := if t ≤ 1 then 14^2 else (12/t)^2

lemma energyBound_integrable : Integrable energyBound rayVolume := by
  change IntegrableOn energyBound (Ioi (0:ℝ)) volume
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · apply (integrableOn_congr_fun (g:=fun _ => (14:ℝ)^2) _ measurableSet_Ioc).mpr
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    intro t ht
    simp [energyBound,ht.2]
  apply (integrableOn_congr_fun (g:=fun t => 12^2*t^(-2:ℝ)) _ measurableSet_Ioi).mpr
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  intro t ht
  dsimp only
  rw [energyBound,ite_eq_right (not_le.mpr ht),div_pow,rpow_neg (zero_le_one.trans (le_of_lt ht)),
    rpow_two,div_eq_mul_inv]

theorem TightLayer.energy (h : TightLayer ν r g) :
    Tendsto (fun i => I (ν i)/r i^3) atTop (𝓝 (I (distribution g))) := by
  have := h.finite
  rw [energy_formula h.weak.1.domination h.integrable]
  let F (i : ℕ) (t : ℝ) := (mass (outside (ν i) (t*r i))/r i)^2
  have a : ∀ᶠ i in atTop, AEStronglyMeasurable (F i) rayVolume := by
    apply Eventually.of_forall
    intro i
    have m : Antitone (fun t => ν i (Iic t)ᶜ) :=
      fun _ _ le => measure_mono (compl_subset_compl.mpr (Iic_subset_Iic.mpr le))
    simp only [F,mass,outside,measureReal_def,Measure.restrict_apply_univ]
    exact ((m.measurable.ennreal_toReal.comp (measurable_id.mul_const (r i))).div_const
      (r i) |>.pow_const 2).aestronglyMeasurable
  have b : ∀ᶠ i in atTop, ∀ᵐ t ∂rayVolume, ‖F i t‖ ≤ energyBound t := by
    filter_upwards [h.half,h.weight,scale_range h.scale] with i k w p
    have := cap_finite k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),energyBound]
    split
    · apply pow_le_pow_left₀ (div_nonneg measureReal_nonneg p.1.le) _ 2
      apply le_trans _ (scaled_mass k p.1 w)
      exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)) p.1.le
    exact pow_le_pow_left₀ (div_nonneg measureReal_nonneg p.1.le) (scaled_tail k p.1 w ht) 2
  apply (tendsto_integral_filter_of_dominated_convergence energyBound a b energyBound_integrable
    (ae_of_all _ fun t => (h.tail_tendsto t).pow 2)).congr'
  exact (h.half.and (scale_range h.scale)).mono fun _ e => (energy_scale e.1 e.2.1).symm

theorem TightLayer.green_energy (h : TightLayer ν r g) :
    Tendsto (fun i => interaction (ν i)/r i^3) atTop (𝓝 (I (distribution g))) := by
  have e := h.energy.sub ((tendsto_nhds_of_tendsto_nhdsWithin h.scale).const_mul 432)
  rw [mul_zero,sub_zero] at e
  apply e.squeeze' h.energy
  · filter_upwards [h.half,h.weight,scale_range h.scale] with i a b p
    have k := half_cap a
    have l := pow_le_pow_left₀ (P_nonneg k) (show P (ν i) ≤ 12*r i^2 by
      linarith only [P_half a,b]) 2
    rw [sub_le_comm,← sub_div,div_le_iff₀ (pow_pos p.1 3)]
    linarith only [interaction_lower k,l]
  filter_upwards [h.half,scale_range h.scale] with i a p
  exact div_le_div_of_nonneg_right (interaction_I (half_cap a)) (pow_nonneg p.1.le 3)

end Reuleaux
