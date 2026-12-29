import Formalization.ReuleauxStability.Profile

/-! §5. Monotone transport for a bounded density on the positive half-line.
The cap `μ ≤ box X` incorporates the support condition. No strict positivity
of the density on its convex hull is assumed. -/

noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter

abbrev box (x : ℝ) : Measure ℝ := volume.restrict (Ioc 0 x)
def mass (μ : Measure ℝ) := μ.real univ
def cumulative (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)

lemma mass_box {x : ℝ} (hx : 0 ≤ x) : mass (box x) = x := by
  simp [mass, box, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hx]

variable {μ : Measure ℝ} {X m : ℝ}

lemma cap_finite (h : μ ≤ box X) : IsFiniteMeasure μ :=
  ⟨(h univ).trans_lt (measure_lt_top _ _)⟩

lemma mass_le_cap (h : μ ≤ box X) (hm : 0 < mass μ) : mass μ ≤ X := by
  have e : mass μ ≤ (box X).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h _)
  simp only [box, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal'] at e
  exact (le_max_iff.mp e).resolve_right hm.not_ge

lemma cumulative_lip (h : μ ≤ box X) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ cumulative μ y - cumulative μ x ∧ cumulative μ y - cumulative μ x ≤ y-x := by
  have := cap_finite h
  have u : μ ≤ volume := h.trans Measure.restrict_le_self
  have le : μ.real (Ioc x y) ≤ volume.real (Ioc x y) :=
    ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (u _)
  rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy)] at le
  unfold cumulative
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic, Iic_sdiff_Iic]
  exact ⟨measureReal_nonneg, le⟩

lemma cumulative_continuous (h : μ ≤ box X) : Continuous (cumulative μ) := by
  suffices LipschitzWith 1 (cumulative μ) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with e|e
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (cumulative_lip h e).1,
      abs_of_nonneg (sub_nonneg.mpr e)]
    exact (cumulative_lip h e).2
  · rw [abs_of_nonneg (cumulative_lip h e).1, abs_of_nonneg (sub_nonneg.mpr e)]
    exact (cumulative_lip h e).2

lemma cumulative_zero (h : μ ≤ box X) : cumulative μ 0 = 0 := by
  have e : μ (Iic 0) = 0 := by
    refine nonpos_iff_eq_zero.mp ((h _).trans ?_)
    rw [box, Measure.restrict_apply measurableSet_Iic,
      (Iic_disjoint_Ioc le_rfl).inter_eq, measure_empty]
  simp [cumulative, measureReal_def, e]

lemma cumulative_end (h : μ ≤ box X) : cumulative μ X = mass μ := by
  have := cap_finite h
  have e : μ (Iic X)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp ((h _).trans ?_)
    rw [box, Measure.restrict_apply measurableSet_Iic.compl,
      (disjoint_compl_left.mono_right Ioc_subset_Iic_self).inter_eq, measure_empty]
  simpa only [cumulative, mass, measureReal_def, e, ENNReal.toReal_zero, add_zero] using
    (measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := X)))

structure Transport (μ : Measure ℝ) (m X : ℝ) where
  r : ℝ → ℝ
  mono : Monotone r
  cap : ∀ t ∈ Icc 0 m, 0 ≤ r t - t ∧ r t - t ≤ X - m
  shift : MonotoneOn (fun t => r t - t) (Icc 0 m)
  push : (box m).map r = μ

theorem transport_exists (h : μ ≤ box X) (hm : 0 < m) (he : mass μ = m) :
    Nonempty (Transport μ m X) := by
  have := cap_finite h
  have hx : m ≤ X := he ▸ mass_le_cap h (by rwa [he])
  have hX := hm.le.trans hx
  let C := cumulative μ
  have c0 : C 0 = 0 := cumulative_zero h
  have cX : C X = m := (cumulative_end h).trans he
  have hc : Monotone C := fun _ _ le => sub_nonneg.mp (cumulative_lip h le).1
  have ct : Continuous C := cumulative_continuous h
  have inv : ∀ t ∈ Icc 0 m, ∃ x ∈ Icc 0 X, C x = t ∧
      ∀ y ∈ Icc 0 X, C y = t → x ≤ y := by
    intro t ht
    have hs : IsCompact (Icc 0 X ∩ C ⁻¹' {t}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage ct)
    have hn : (Icc 0 X ∩ C ⁻¹' {t}).Nonempty := by
      obtain ⟨x,hx',e⟩ := intermediate_value_Icc hX ct.continuousOn
        (show t ∈ Icc (C 0) (C X) by rwa [c0, cX])
      exact ⟨x,hx',e⟩
    obtain ⟨x,⟨h₁,h₂⟩,hl⟩ := hs.exists_isLeast hn
    exact ⟨x,h₁,h₂,fun _ hy e => hl ⟨hy,e⟩⟩
  let clip := fun t : ℝ => max 0 (min m t)
  have cl : ∀ t, clip t ∈ Icc 0 m :=
    fun _ => ⟨le_max_left .., max_le hm.le (min_le_left ..)⟩
  choose r hr er lr using fun t => inv (clip t) (cl t)
  have cc : ∀ t ∈ Icc 0 m, clip t = t :=
    fun _ ht => by simp [clip, min_eq_right ht.2, max_eq_right ht.1]
  have le : ∀ t y, y ∈ Icc 0 X → clip t ≤ C y → r t ≤ y := by
    intro t y hy et
    by_contra! lt
    exact lt.not_ge (lr t y hy (le_antisymm ((hc lt.le).trans_eq (er t)) et))
  have rm : Monotone r := by
    intro x y ex
    apply le x _ (hr y)
    rw [er]
    exact max_le_max le_rfl (min_le_min le_rfl ex)
  have ep : ∀ t ∈ Icc 0 m, C (r t) = t := fun t ht => (er t).trans (cc t ht)
  refine ⟨⟨r, rm, ?_, ?_, ?_⟩⟩
  · intro t ht
    have a := (cumulative_lip h (hr t).1).2
    have b := (cumulative_lip h (hr t).2).2
    change C (r t) - C 0 ≤ _ at a
    change C X - C (r t) ≤ _ at b
    rw [c0, ep t ht] at a
    rw [cX, ep t ht] at b
    constructor <;> linarith
  · intro x a y b xy
    have d := (cumulative_lip h (rm xy)).2
    change C (r y) - C (r x) ≤ _ at d
    rw [ep x a, ep y b] at d
    linarith
  · apply Measure.ext_of_Iic
    intro y
    have cy : C y ≤ m := he ▸ measureReal_mono (subset_univ (Iic y)) (μ := μ)
    have eq : r ⁻¹' Iic y ∩ Ioc 0 m = Ioc 0 (C y) := by
      ext t
      constructor
      · rintro ⟨hy, ht⟩
        exact ⟨ht.1, (ep t (Ioc_subset_Icc_self ht)).symm.trans_le (hc hy)⟩
      · rintro ⟨ht, ht'⟩
        have tm := ht'.trans cy
        refine ⟨?_, ht, tm⟩
        change r t ≤ y
        rcases le_total X y with hy|hy
        · exact (hr t).2.trans hy
        have h0 : 0 ≤ y := by
          by_contra! lt
          exact (ht.trans_le ht').not_ge ((hc lt.le).trans_eq c0)
        exact le t y ⟨h0,hy⟩ ((cc t ⟨ht.le,tm⟩).trans_le ht')
    rw [Measure.map_apply rm.measurable measurableSet_Iic, box,
      Measure.restrict_apply (rm.measurable measurableSet_Iic), eq, Real.volume_Ioc,
      sub_zero, show C y = (μ (Iic y)).toReal from rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Reuleaux
