import Formalization.ReuleauxStability.LocalMoments

/-! Mass tightness on the ray. The first moment is bounded but need
not be tight; its possible loss is retained in the inequality of §4. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} {ν : ℕ → Measure ℝ} {r : ℕ → ℝ} {g : ℝ → ℝ} {s R : ℝ}

structure TightLayer (ν : ℕ → Measure ℝ) (r : ℕ → ℝ) (g : ℝ → ℝ) : Prop
    extends LocalLayer ν r g where
  weight : ∀ᶠ i in atTop, W (ν i) ≤ r i^2

lemma mass_split (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    mass (core μ R) + mass (outside μ R) = mass μ := by
  rw [mass,mass,mass,core,outside,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ]
  exact measureReal_add_measureReal_compl measurableSet_Iic

lemma scaled_mass (h : Half μ) (p : 0 < s) (w : W μ ≤ s^2) :
    mass μ/s ≤ 14 := by
  rw [div_le_iff₀ p]
  exact (mass_sqrt (half_cap h)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨p.le,w⟩) (by norm_num))

lemma scaled_tail (h : Half μ) (p : 0 < s) (w : W μ ≤ s^2) (q : 0 < R) :
    mass (outside μ (R*s))/s ≤ 12/R := by
  have := cap_finite h
  have i : outside μ (R*s) ≤ μ := Measure.restrict_le_self
  have := cap_finite (i.trans h)
  have a := integrable_sector (half_cap h) continuous_id
  have e := integral_mono_ae (integrable_const (R*s)) (a.mono_measure i)
    (show ∀ᵐ x ∂outside μ (R*s), R*s ≤ id x from
      (ae_restrict_mem measurableSet_Iic.compl).mono fun _ hx => (lt_of_not_ge hx).le)
  rw [integral_const,smul_eq_mul,← mass] at e
  have b : P (outside μ (R*s)) ≤ P μ :=
    integral_mono_measure i ((ae_cap h).mono fun _ t => t.1) a
  have m : mass (outside μ (R*s))*(R*s) ≤ P μ := e.trans b
  rw [div_le_div_iff₀ p q]
  apply le_of_mul_le_mul_right _ p
  linarith only [m,P_half h,w]

lemma TightLayer.finite (h : TightLayer ν r g) : IsFiniteMeasure (distribution g) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  apply (aecover_Iic (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).integrable_of_integral_bounded_of_nonneg_ae
    14 _ (ae_of_all _ fun _ => zero_le_one)
  · apply Eventually.of_forall
    intro R
    rw [setIntegral_const,smul_eq_mul,mul_one,← measureReal_restrict_apply_univ,← core,← mass]
    apply le_of_tendsto (h.mass_limit R)
    filter_upwards [h.half,h.weight,scale_range h.scale] with n a b c
    have := cap_finite a
    exact (div_le_div_of_nonneg_right (show mass (core (ν n) (R*r n)) ≤ mass (ν n) from
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)) c.1.le).trans
      (scaled_mass a c.1 b)
  · intro R
    have := cap_finite (ray_cut h.weak.1.domination R)
    change Integrable (fun _ => (1:ℝ)) (core (distribution g) R)
    exact integrable_const _

lemma TightLayer.integrable (h : TightLayer ν r g) :
    Integrable (fun x => x) (distribution g) := by
  apply (aecover_Iic (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).integrable_of_integral_bounded_of_nonneg_ae
    12 _ (ae_mono h.weak.1.domination ((ae_restrict_mem measurableSet_Ioi).mono fun _ a => le_of_lt a))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R p
    apply le_of_tendsto (h.P_limit R)
    filter_upwards [h.half,h.weight,scaled_inside h.scale p] with n a b c
    have j := cut_at a c.2.1
    rw [div_le_iff₀ (pow_pos c.1 2)]
    linarith only [j.P_eq,P_nonneg (half_cap j.outer),P_half a,b]
  intro R
  apply Integrable.mono_measure _ (ray_cut h.weak.1.domination R)
  exact ((show Continuous (fun x : ℝ => x) by fun_prop).continuousOn.integrableOn_compact
    (isCompact_Icc (a:=0) (b:=R))).mono_set Ioc_subset_Icc_self

lemma TightLayer.first_moment (h : TightLayer ν r g) :
    Tendsto (fun R => P (core (distribution g) R)) atTop (𝓝 (P (distribution g))) :=
  (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated h.integrable

lemma TightLayer.mass_tendsto (h : TightLayer ν r g) :
    Tendsto (fun n => mass (ν n)/r n) atTop (𝓝 (mass (distribution g))) := by
  have := h.finite
  have b : Tendsto (fun R => mass (core (distribution g) R)) atTop (𝓝 (mass (distribution g))) := by
    simpa only [Function.comp_def,mass,core,measureReal_def,Measure.restrict_apply_univ] using
      (ENNReal.tendsto_toReal (measure_ne_top (distribution g) univ)).comp
        (tendsto_measure_Iic_atTop (distribution g))
  have c := b.add ((tendsto_const_nhds (x:=(12:ℝ))).div_atTop (tendsto_id (α:=ℝ)))
  rw [add_zero] at c
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨R,e⟩ := (b.eventually (Ioi_mem_nhds hy)).exists
    filter_upwards [(h.mass_limit R).eventually (Ioi_mem_nhds (show y < _ from e)),
      h.half,scale_range h.scale] with n l a p
    have := cap_finite a
    exact lt_of_lt_of_le l (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)) p.1.le)
  intro y hy
  obtain ⟨R,p,e⟩ := ((eventually_gt_atTop (0:ℝ)).and (c.eventually (Iio_mem_nhds hy))).exists
  have u := (h.mass_limit R).add_const (12/R)
  filter_upwards [u.eventually (Iio_mem_nhds (show _ < y from e)),h.half,h.weight,
    scale_range h.scale] with n l a w q
  have := cap_finite a
  rw [← mass_split (ν n) (R*r n),add_div]
  exact lt_of_le_of_lt (add_le_add_right (scaled_tail a q.1 w p) _) l

lemma TightLayer.tail_tendsto (h : TightLayer ν r g) (R : ℝ) :
    Tendsto (fun n => mass (outside (ν n) (R*r n))/r n) atTop
      (𝓝 (mass (outside (distribution g) R))) := by
  have := h.finite
  have b := h.mass_tendsto.sub (h.mass_limit R)
  rw [← mass_split (distribution g) R,add_sub_cancel_left] at b
  apply b.congr'
  filter_upwards [h.half] with i a
  have := cap_finite a
  rw [← sub_div,← mass_split (ν i) (R*r i),add_sub_cancel_left]

end Reuleaux
