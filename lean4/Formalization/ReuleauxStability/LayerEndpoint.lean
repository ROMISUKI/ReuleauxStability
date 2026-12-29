import Formalization.ReuleauxStability.LocalMoments

/-! Essential right endpoints of truncated limiting layers. Every
strictly interior cut leaves positive mass beyond the cut. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} {g : ℝ → ℝ} {X R x : ℝ}

lemma core_core (μ : Measure ℝ) (l : x ≤ R) : core (core μ R) x = core μ x :=
  Measure.restrict_restrict_of_subset (Iic_subset_Iic.mpr l)

lemma cap_mass_pos (h : μ ≤ box R) (p : 0 < P μ) : 0 < mass μ := by
  have := cap_finite h
  apply lt_of_le_of_ne measureReal_nonneg
  intro e
  have z : μ = 0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp e.symm)
  simp [z,P] at p

lemma cap_cumulative (h : μ ≤ box R) (x : ℝ) : μ ≤ box x ↔ cumulative μ x = mass μ := by
  have := cap_finite h
  rw [cumulative,mass,measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
    ← ae_mem_iff_measure_eq measurableSet_Iic.nullMeasurableSet]
  refine ⟨fun a => (ae_cap a).mono fun _ y => y.2,fun a => ?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem a]
  exact ray_cut (h.trans (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) x

theorem endpoint_exists (h : μ ≤ box R) (p : 0 < P μ) : ∃ X, Endpoint μ X := by
  have c : IsClosed {x | μ ≤ box x} := by
    simp_rw [cap_cumulative h]
    exact isClosed_eq (cumulative_continuous h) continuous_const
  have b : BddBelow {x | μ ≤ box x} :=
    ⟨mass μ,fun _ hx => mass_le_cap hx (cap_mass_pos h p)⟩
  exact ⟨_,c.isLeast_csInf ⟨R,h⟩ b⟩

lemma Endpoint.pos (e : Endpoint μ X) (p : 0 < P μ) : 0 < X :=
  (cap_mass_pos e.1 p).trans_le (mass_le_cap e.1 (cap_mass_pos e.1 p))

lemma Endpoint.core_eq (e : Endpoint μ X) : core μ X = μ :=
  Measure.restrict_eq_self_of_ae_mem ((ae_cap e.1).mono fun _ y => y.2)

lemma Endpoint.reserve_mass (e : Endpoint (core μ R) X) (h : μ ≤ rayVolume) (l : x < X) :
    mass (core μ x) < mass (core μ R) := by
  have a := ray_cut h R
  have := cap_finite a
  have q : x ≤ R := l.le.trans (e.2 a)
  rw [← core_core μ q,mass,core,measureReal_restrict_apply_univ]
  refine lt_of_le_of_ne (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))) ?_
  exact fun v => l.not_ge (e.2 ((cap_cumulative a x).mpr v))

lemma endpoint_power (h : μ ≤ rayVolume) (e : Endpoint (core μ R) X) (n : ℕ) :
    Tendsto (fun t => ∫ x, x^n ∂core μ (X-t)) (𝓝[>] 0)
      (𝓝 (∫ x, x^n ∂core μ R)) := by
  have : NullSingletonClass μ := ⟨fun x =>
    nonpos_iff_eq_zero.mp ((h _).trans_eq (measure_singleton x))⟩
  have b := ray_cut h R
  have k : X ≤ R := e.2 b
  have a : IntegrableOn (fun x => x^n) (Iic R) μ :=
    (integrable_indicator_iff measurableSet_Iic).mp ((ray_pow R n).mono_measure h)
  have l : Tendsto (fun t => X-t) (𝓝[>] 0) (𝓝[Iic R] X) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sub_zero] using (tendsto_const_nhds (x:=X)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (sub_le_self _ (le_of_lt ht)).trans k
  have y := (a.continuousOn_Iic_primitive_Iic X k).tendsto.comp l
  have z : core μ X = core μ R := (core_core μ k).symm.trans e.core_eq
  rw [← z]
  exact y

lemma endpoint_P (h : μ ≤ rayVolume) (e : Endpoint (core μ R) X) :
    Tendsto (fun t => P (core μ (X-t))) (𝓝[>] 0) (𝓝 (P (core μ R))) := by
  simpa only [P,pow_one] using endpoint_power h e 1

lemma endpoint_J (h : μ ≤ rayVolume) (e : Endpoint (core μ R) X) :
    Tendsto (fun t => J (core μ (X-t))) (𝓝[>] 0) (𝓝 (J (core μ R))) :=
  endpoint_power h e 2

end Reuleaux
