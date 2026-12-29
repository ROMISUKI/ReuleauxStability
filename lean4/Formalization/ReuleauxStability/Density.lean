import Formalization.ReuleauxStability.SharpProfile

/-! Theorem `density_profile` is the function formulation of Lemma 5.1.
All a.e. restrictions, including the equality statement, are on `ℝ₊`. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter

abbrev halfLine : Measure ℝ := volume.restrict (Ici 0)
def distribution (g : ℝ → ℝ) : Measure ℝ :=
  halfLine.withDensity (fun x => ENNReal.ofReal (g x))

structure Density (g : ℝ → ℝ) (X : ℝ) : Prop where
  measurable : AEMeasurable g halfLine
  range : ∀ᵐ x ∂halfLine, g x ∈ Icc (0:ℝ) 1
  endpoint : IsLeast {a | ∀ᵐ x ∂halfLine, a < x → g x = 0} X

variable {g f : ℝ → ℝ} {X Y : ℝ}

lemma box_density (p : ℝ) :
    box p = halfLine.withDensity ((Icc 0 p).indicator 1) := by
  rw [withDensity_indicator_one measurableSet_Icc,halfLine,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left Icc_subset_Ici_self]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

lemma Density.cap (h : Density g X) : distribution g ≤ box X := by
  rw [distribution,box_density]
  apply withDensity_mono
  have endpt : ∀ᵐ x ∂halfLine, X < x → g x = 0 := h.endpoint.1
  filter_upwards [h.range,endpt,ae_restrict_mem measurableSet_Ici] with x hx he h0
  rcases le_or_gt x X with e|e
  · rw [indicator_of_mem (show x ∈ Icc 0 X from ⟨h0,e⟩), Pi.one_apply]
    exact ENNReal.ofReal_le_one.mpr hx.2
  · simp [he e]

lemma Density.interval_iff (h : Density g X) (p : ℝ) :
    distribution g = box p ↔ g =ᵐ[halfLine] (Icc 0 p).indicator 1 := by
  rw [distribution, box_density,
    withDensity_eq_iff_of_sigmaFinite (g := (Icc 0 p).indicator 1)
      h.measurable.ennreal_ofReal (measurable_const.indicator measurableSet_Icc).aemeasurable]
  constructor
  · intro eq
    filter_upwards [eq,h.range] with x hx hg
    have e := congrArg ENNReal.toReal hx
    rw [ENNReal.toReal_ofReal hg.1] at e
    by_cases a : x ∈ Icc 0 p <;> simpa [a] using e
  · intro eq
    filter_upwards [eq] with x hx
    by_cases a : x ∈ Icc 0 p <;> simp [hx,a]

lemma Density.endpoint_eq (h : Density g X) {p : ℝ} (hp : 0 < p)
    (e : distribution g = box p) : X = p := by
  have hh := h.cap
  rw [e] at hh
  have m := mass_box hp.le
  refine le_antisymm (h.endpoint.2 ?_)
    (m.symm.trans_le (mass_le_cap hh (by rwa [m])))
  change ∀ᵐ x ∂halfLine, p < x → g x = 0
  filter_upwards [(h.interval_iff p).mp e] with x hx
  intro l
  rw [hx, indicator_of_notMem (show x ∉ Icc 0 p from fun h' => l.not_ge h'.2)]

lemma Density.integrate (h : Density g X) (u : ℝ → ℝ) :
    (∫ x, u x ∂distribution g) = ∫ x in Ici (0:ℝ), g x * u x := by
  rw [distribution, integral_withDensity_eq_integral_toReal_smul₀
    h.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [h.range] with x hx
  rw [ENNReal.toReal_ofReal hx.1, smul_eq_mul]

lemma Density.mass_eq (h : Density g X) : mass (distribution g) = ∫ x in Ici (0:ℝ), g x := by
  simpa [mass] using h.integrate (fun _ => 1)

/-- Two arbitrary boundedly supported densities of equal positive mass.
Here `p = √(P₁+P₂)`, so `p^3` is `(P₁+P₂)^(3/2)`. -/
theorem density_profile (h : Density g X) (k : Density f Y)
    (hm : 0 < ∫ x in Ici (0:ℝ), g x)
    (hk : (∫ x in Ici (0:ℝ), f x) = ∫ x in Ici (0:ℝ), g x) :
    let p := Real.sqrt (P (distribution g) + P (distribution f))
    let E := objective (distribution g) (distribution f) X Y
    E ≤ gamma * p^3 ∧ (E = gamma * p^3 ↔
      g =ᵐ[halfLine] (Icc 0 p).indicator 1 ∧ f =ᵐ[halfLine] (Icc 0 p).indicator 1) := by
  have h₁ : 0 < mass (distribution g) := by rwa [h.mass_eq]
  have h₂ : mass (distribution f) = mass (distribution g) := by rwa [h.mass_eq,k.mass_eq]
  obtain ⟨hp,le,rigid⟩ := sharp_profile_cap h.cap k.cap h₁ h₂
  dsimp only
  rw [← h.interval_iff, ← k.interval_iff]
  refine ⟨le, fun eq => rigid eq.ge, fun ⟨a,b⟩ => ?_⟩
  have ex := h.endpoint_eq hp a
  have ey := k.endpoint_eq hp b
  exact (congrArg₂ (fun μ ν => objective μ ν X Y) a b).trans
    (by rw [ex,ey]; exact objective_box hp.le)

end Reuleaux
