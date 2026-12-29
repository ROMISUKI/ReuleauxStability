import Formalization.ReuleauxStability.Realization

/-! Recover a sector measure from its Green potential. Two evaluations
bound the sine-weighted cumulative distribution on either side of the
evaluation interval. Continuity then determines the distribution. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

def sineMeasure (μ : Measure ℝ) := μ.withDensity (fun x => ENNReal.ofReal (sin x))

variable {μ ν ξ : Measure ℝ} {x y s : ℝ} {K : Body}

lemma sine_cap (h : μ ≤ box L) : sineMeasure μ ≤ box L := by
  apply le_trans _ h
  conv_rhs => rw [← withDensity_one (μ:=μ)]
  exact withDensity_mono (ae_of_all _ fun t => ENNReal.ofReal_le_one.mpr (sin_le_one t))

lemma sine_recover (h : μ ≤ box L) :
    (sineMeasure μ).withDensity (fun x => (ENNReal.ofReal (sin x))⁻¹) = μ :=
  withDensity_inv_same continuous_sin.measurable.ennreal_ofReal
    ((ae_inner h).mono fun _ hx => (ENNReal.ofReal_pos.mpr (sin_pos hx)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

lemma sine_cumulative (h : μ ≤ box L) (x : ℝ) :
    cumulative (sineMeasure μ) x = ∫ t, (Iic x).indicator sin t ∂μ := by
  rw [cumulative,sineMeasure,withDensity_real_apply_eq_integral
    continuous_sin.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) measurableSet_Iic.nullMeasurableSet,
    integral_indicator measurableSet_Iic]
  exact integral_congr_ae ((ae_restrict_of_ae (ae_sector h)).mono fun _ ht =>
    ENNReal.toReal_ofReal (sin_nonneg ht))

lemma green_secant (hx : x ∈ sector) (hy : y ∈ sector) (l : x ≤ y) (hs : s ∈ sector) :
    sin (y-x) * (Iic x).indicator sin s ≤ sin y*G x s-sin x*G y s ∧
    sin y*G x s-sin x*G y s ≤ sin (y-x) * (Iic y).indicator sin s := by
  have e := congrArg (fun t => sin s*t) (green_difference y x)
  constructor
  · rcases le_or_gt s x with t|t
    · rw [indicator_of_mem (show s ∈ Iic x from t),G_right t,G_right (t.trans l)]
      linarith only [e]
    rw [indicator_of_notMem (show s ∉ Iic x from t.not_ge),mul_zero,G_left t.le]
    have i := G_major hs hy
    rw [G_comm] at i
    linarith only [mul_le_mul_of_nonneg_left i (sin_nonneg hx)]
  rcases le_or_gt s y with t|t
  · rw [indicator_of_mem (show s ∈ Iic y from t),G_right t]
    linarith only [e,mul_le_mul_of_nonneg_left (G_major hx hs) (sin_nonneg hy)]
  rw [indicator_of_notMem (show s ∉ Iic y from t.not_ge),G_left (l.trans t.le),G_left t.le]
  exact le_of_eq (by ring)

lemma green_cumulative_bounds (h : μ ≤ box L) (hx : x ∈ sector) (hy : y ∈ sector) (l : x ≤ y) :
    sin (y-x)*cumulative (sineMeasure μ) x ≤ sin y*v μ x-sin x*v μ y ∧
    sin y*v μ x-sin x*v μ y ≤ sin (y-x)*cumulative (sineMeasure μ) y := by
  have i := (integrable_sector h (show Continuous (G x) by unfold G; fun_prop)).const_mul (sin y)
  have j := (integrable_sector h (show Continuous (G y) by unfold G; fun_prop)).const_mul (sin x)
  have k (t : ℝ) := ((integrable_sector h continuous_sin).indicator
    (measurableSet_Iic (a:=t))).const_mul (sin (y-x))
  rw [sine_cumulative h,sine_cumulative h,v,v,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_sub i j]
  exact ⟨integral_mono_ae (k x) (i.sub j)
      ((ae_sector h).mono fun _ hs => (green_secant hx hy l hs).1),
    integral_mono_ae (i.sub j) (k y) ((ae_sector h).mono fun _ hs => (green_secant hx hy l hs).2)⟩

lemma green_cumulative_le (h : μ ≤ box L) (k : ν ≤ box L) (e : EqOn (v μ) (v ν) sector)
    (hx : x ∈ innerSector) : cumulative (sineMeasure μ) x ≤ cumulative (sineMeasure ν) x := by
  have t := (cumulative_continuous (sine_cap k)).continuousWithinAt (x:=x) (s:=Ioi x)
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  have i := Ioo_subset_Icc_self hx
  have j : y ∈ sector := ⟨i.1.trans hy.1.le,hy.2.le⟩
  have p : 0 < sin (y-x) := sin_pos ⟨sub_pos.mpr hy.1,by linarith [hy.2,hx.1]⟩
  have b := (green_cumulative_bounds h i j hy.1.le).1
  rw [e i,e j] at b
  exact le_of_mul_le_mul_left (b.trans (green_cumulative_bounds k i j hy.1.le).2) p

theorem green_injective (h : μ ≤ box L) (k : ν ≤ box L) (e : EqOn (v μ) (v ν) sector) :
    μ = ν := by
  have a := sine_cap h
  have b := sine_cap k
  have := cap_finite a
  have := cap_finite b
  have i : EqOn (cumulative (sineMeasure μ)) (cumulative (sineMeasure ν)) innerSector :=
    fun _ hx => le_antisymm (green_cumulative_le h k e hx) (green_cumulative_le k h e.symm hx)
  have j := i.closure (cumulative_continuous a) (cumulative_continuous b)
  rw [innerSector,closure_Ioo L_pos.ne] at j
  have u {σ : Measure ℝ} (c : σ ≤ box L) (x : ℝ) :
      cumulative σ x = cumulative σ (max 0 (min x L)) := by
    have := cap_finite c
    rcases le_total x 0 with l|l
    · rw [max_eq_left ((min_le_left x L).trans l),cumulative_zero c]
      exact le_antisymm (by linarith only [(cumulative_lip c l).1,cumulative_zero c]) measureReal_nonneg
    rcases le_total x L with r|r
    · rw [min_eq_left r,max_eq_right l]
    rw [min_eq_right r,max_eq_right L_pos.le,cumulative_end c]
    exact le_antisymm (measureReal_mono (subset_univ _))
      (by linarith only [(cumulative_lip c r).1,cumulative_end c])
  have r : sineMeasure μ = sineMeasure ν := by
    apply Measure.ext_of_Iic
    intro x
    rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
      ← cumulative,← cumulative,u a x,u b x]
    exact j ⟨le_max_left ..,max_le L_pos.le (min_le_right ..)⟩
  exact (sine_recover h).symm.trans (by rw [r,sine_recover k])

theorem Realizes.measures (r : Realizes K μ ν ξ) (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    μ₀ K = μ ∧ μ₁ K = ν ∧ μ₂ K = ξ := by
  obtain ⟨a,b,c,_,i,j,m⟩ := green_representation r.1 r.2.1
  exact ⟨green_injective a h (i.trans r.2.2.1.symm),
    green_injective b k (j.trans r.2.2.2.1.symm),
    green_injective c l (m.trans r.2.2.2.2.symm)⟩

theorem realize_measures (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) (e : Matched μ ν ξ) :
    ∃ K : Body, UnitWidth K ∧ Nodes K ∧ μ₀ K = μ ∧ μ₁ K = ν ∧ μ₂ K = ξ := by
  obtain ⟨K,r⟩ := green_realization h k l e
  exact ⟨K,r.1,r.2.1,r.measures h k l⟩

end Reuleaux
