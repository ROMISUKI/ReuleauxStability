import Formalization.ReuleauxStability.Halves
import Formalization.ReuleauxStability.Gain

/-! An equal-mass truncation in the original angular variable. A reserve
of mass beyond the cut controls the positive residual before the cut. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter

variable {μ α β : Measure ℝ} {X m x s ρ : ℝ}

structure Cut (μ α β : Measure ℝ) (X : ℝ) : Prop where
  half : Half μ
  inside : X ∈ halfSector
  core : α ≤ box X
  outer : Half β
  beyond : ∀ᵐ x ∂β, X ≤ x
  split : α + β = μ

lemma Cut.cap (c : Cut μ α β X) : α ≤ box L :=
  c.core.trans (box_cap (half_sector c.inside))
lemma Cut.W_eq (c : Cut μ α β X) : W α + W β = W μ :=
  (add_W c.cap (half_cap c.outer)).symm.trans (congrArg W c.split)
lemma Cut.v_eq (c : Cut μ α β X) : v α + v β = v μ :=
  (add_v c.cap (half_cap c.outer)).symm.trans (congrArg v c.split)
lemma Cut.P_eq (c : Cut μ α β X) : P α + P β = P μ := by
  have e := integral_add_measure (integrable_sector c.cap continuous_id)
    (integrable_sector (half_cap c.outer) continuous_id)
  rw [c.split] at e
  exact e.symm
lemma Cut.mass_eq (c : Cut μ α β X) : mass α + mass β = mass μ := by
  have := cap_finite c.cap
  have := cap_finite (half_cap c.outer)
  rw [← c.split,mass,mass,mass,measureReal_def,measureReal_def,measureReal_def,
    add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma cut_exists (h : Half μ) (q : 0 ≤ m) (l : m ≤ mass μ) :
    ∃ α β X, Cut μ α β X ∧ mass α = m := by
  obtain ⟨X,a,b⟩ := intermediate_value_Icc (half_pos L_pos).le
    (cumulative_continuous h).continuousOn
    (show m ∈ Icc (cumulative μ 0) (cumulative μ (L/2)) by
      rw [cumulative_zero h,cumulative_end h]; exact ⟨q,l⟩)
  refine ⟨μ.restrict (Iic X),μ.restrict (Iic X)ᶜ,X,
    ⟨h,a,cap_restrict (half_cap h) X,Measure.restrict_le_self.trans h,?_,
      Measure.restrict_add_restrict_compl measurableSet_Iic⟩,?_⟩
  · exact (ae_restrict_mem measurableSet_Iic.compl).mono fun _ hx => (lt_of_not_ge hx).le
  · rw [mass,measureReal_restrict_apply_univ]; exact b

lemma Cut.endpoint (c : Cut μ α β X) : X*mass β ≤ P μ := by
  have h := half_cap c.outer
  have := cap_finite h
  have e := integral_mono_ae (integrable_const X) (integrable_sector h continuous_id) c.beyond
  rw [integral_const,smul_eq_mul,mul_comm] at e
  exact e.trans ((le_add_of_nonneg_left (P_nonneg c.cap)).trans_eq c.P_eq)

lemma interaction_P (h : μ ≤ box L) : interaction μ ≤ mass μ*P μ := by
  have := cap_finite h
  have e := integral_mono_ae (integrable_v h h) (integrable_const (P μ))
    ((ae_sector h).mono fun _ hx => potential_P h hx)
  rwa [integral_const,smul_eq_mul] at e

lemma interaction_I (h : μ ≤ box L) : interaction μ ≤ I μ := by
  have := cap_finite h
  have i : Integrable (fun z : ℝ × ℝ => min z.1 z.2) (μ.prod μ) := by
    apply Integrable.mono_measure _ (Measure.prod_mono h h)
    rw [box,Measure.prod_restrict]
    exact ((show Continuous (fun z : ℝ × ℝ => min z.1 z.2) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold interaction v I
  rw [← integral_prod _ (integrable_G h h)]
  apply integral_mono_ae (integrable_G h h) i
  have q : ∀ᵐ z ∂μ.prod μ, z.1 ∈ sector ∧ z.2 ∈ sector :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
      ((ae_sector h).mono fun _ a => (ae_sector h).mono fun _ b => ⟨a,b⟩)
  filter_upwards [q] with z hz
  obtain ⟨a,b⟩ := hz
  have p : min z.1 z.2 ∈ sector := ⟨le_min a.1 b.1,(min_le_left _ _).trans a.2⟩
  have q : max z.1 z.2 ∈ sector := ⟨a.1.trans (le_max_left ..),max_le a.2 b.2⟩
  exact (mul_le_of_le_one_right (sin_nonneg p) (a_bounds q).2).trans (sin_le p.1)

lemma Cut.interaction_le (c : Cut μ α β X) :
    interaction μ ≤ I α + 2*mass β*P μ := by
  have k := half_cap c.outer
  have := cap_finite k
  have e := integral_mono_ae (integrable_v c.cap k) (integrable_const (P α))
    ((ae_sector k).mono fun _ hx => potential_P c.cap hx)
  rw [integral_const,smul_eq_mul,← mass] at e
  have s := interaction_add c.cap k
  rw [c.split] at s
  linarith only [e,s,interaction_I c.cap,interaction_P k,
    mul_nonneg (show 0 ≤ mass β from measureReal_nonneg) (P_nonneg k),
    congrArg (fun t => mass β*t) c.P_eq]

lemma reserve_point (hs : s ∈ innerSector) (b : s ≤ L/2) (hx : x ∈ sector) (q : x ≤ s) :
    G x s - A x*(S*w s) ≤ S*w s-(s-x)/16 := by
  have y : s/2 ∈ sector := ⟨by linarith [hs.1],by linarith [hs.1,hs.2]⟩
  have r := sine_growth L_mem (x:=x-s/2) (y:=s/2)
    (by linarith [hx.1,y.2]) y.2 (by linarith)
  rw [cos_L] at r
  have m := (weight_comparable (Ioo_subset_Icc_self hs)).1
  rw [min_eq_left (by linarith : s ≤ L-s)] at m
  have u : sin (s/2) ≤ 8*(S*w s) := by
    linarith [sin_le y.1,mul_le_mul_of_nonneg_right S_lower.le (w_pos hs).le]
  have p := mul_pos S_pos (w_pos hs)
  have i : 0 < sin (s/2) := by linarith [sin_lower y,hs.1]
  have e : G x s - A x*(S*w s) = residual s x*(S*w s) := by
    rw [residual,U,sub_mul,div_mul_cancel₀ _ p.ne']
  rw [e,residual_left hs q,div_mul_eq_mul_div,div_le_iff₀ i]
  linarith only [mul_le_mul_of_nonneg_right r p.le,
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q)]

lemma Cut.reserve (c : Cut μ α β X) (hx : x ∈ sector) (q : x ≤ X) :
    v β x - A x*E β ≤ E β-(X-x)/16*mass β := by
  have h := half_cap c.outer
  have := cap_finite h
  have i := integrable_sector h (show Continuous (G x) by unfold G; fun_prop)
  have j := (integrable_sector h continuous_w).const_mul S
  have e : (X-x)/16*mass β = ∫ _ : ℝ, (X-x)/16 ∂β := by
    rw [integral_const,smul_eq_mul,mass,mul_comm]
  rw [e,v,E,W,← integral_const_mul,← integral_const_mul,
    ← integral_sub i (j.const_mul _),← integral_sub j (integrable_const _)]
  apply integral_mono_ae (i.sub (j.const_mul _)) (j.sub (integrable_const _))
  filter_upwards [ae_inner h,ae_cap c.outer,c.beyond] with s hs b r
  exact (reserve_point hs b.2 hx (q.trans r)).trans
    (sub_le_sub_left (by linarith : (X-x)/16 ≤ (s-x)/16) _)

end Reuleaux
