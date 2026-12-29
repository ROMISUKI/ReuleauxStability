import Formalization.ReuleauxStability.Curvature
import Formalization.ReuleauxStability.Green

/-! §2. Variation of constants with a.e. curvature, via the absolutely
continuous Wronskians of the support function and the two sine weights. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter

def defect (K : Body) (x : ℝ) := 1-radius K x
def defectMeasure (K : Body) :=
  (box L).withDensity (fun s => ENNReal.ofReal (defect K s))

variable {K : Body}

lemma measurable_defect (K : Body) : Measurable (defect K) := by
  unfold defect radius
  exact measurable_const.sub ((measurable_deriv _).add (continuous_angular _).measurable)

lemma UnitWidth.defect_bounds (h : UnitWidth K) :
    ∀ᵐ x : ℝ, defect K x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [h.radius_bounds] with x hx
  unfold defect
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

lemma UnitWidth.defect_cap (h : UnitWidth K) : defectMeasure K ≤ box L := by
  unfold defectMeasure
  conv_rhs => rw [← withDensity_one (μ := box L)]
  apply withDensity_mono
  filter_upwards [ae_mono (show box L ≤ volume from Measure.restrict_le_self)
    h.defect_bounds] with x hx
  exact ENNReal.ofReal_le_one.mpr hx.2

lemma defect_integral (h : UnitWidth K) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ L) (e : u ≤ v)
    (f : ℝ → ℝ) :
    (∫ x in u..v, f x ∂defectMeasure K) = ∫ x in u..v, defect K x * f x := by
  rw [intervalIntegral.integral_of_le e,intervalIntegral.integral_of_le e,
    defectMeasure,restrict_withDensity measurableSet_Ioc,box,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hu hv),
    integral_withDensity_eq_integral_toReal_smul (measurable_defect K).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self h.defect_bounds] with t ht
  rw [ENNReal.toReal_ofReal ht.1,smul_eq_mul]

lemma defect_full (_h : UnitWidth K) (f : ℝ → ℝ) :
    (∫ x, f x ∂defectMeasure K) = ∫ x in (0:ℝ)..L, f x ∂defectMeasure K := by
  rw [intervalIntegral.integral_of_le L_pos.le,defectMeasure,
    restrict_withDensity measurableSet_Ioc,box,Measure.restrict_restrict_of_subset le_rfl]

def primitive (g s c : ℝ → ℝ) (x : ℝ) := (g x-1)*c x - deriv g x*s x

lemma defect_primitive (h : UnitWidth K) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ L) (e : u ≤ v)
    (s c : ℝ → ℝ) (hs : ∀ x, HasDerivAt s (c x) x) (hc : ∀ x, HasDerivAt c (-s x) x) :
    (∫ x in u..v, s x ∂defectMeasure K) =
    primitive (angular K) s c v - primitive (angular K) s c u := by
  have cs : ContDiff ℝ 1 s := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hs x).differentiableAt,?_⟩
    rw [show deriv s = c from funext fun x => (hs x).deriv]
    exact continuous_iff_continuousAt.mpr fun x => (hc x).continuousAt
  have cc : ContDiff ℝ 1 c := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hc x).differentiableAt,?_⟩
    rw [show deriv c = fun x => -s x from funext fun x => (hc x).deriv]
    exact cs.continuous.neg
  have ac : AbsolutelyContinuousOnInterval (primitive (angular K) s c) u v :=
    (((h.smooth.sub (contDiff_const (c:=(1:ℝ)))).contDiffOn.absolutelyContinuousOnInterval).fun_mul
      cc.contDiffOn.absolutelyContinuousOnInterval).sub
      ((h.derivative_ac u v).fun_mul cs.contDiffOn.absolutelyContinuousOnInterval)
  rw [defect_integral h hu hv e,← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(h.derivative_ac u v).ae_differentiableAt] with x hx hx'
  have dh := (h.angular_deriv x).differentiableAt.hasDerivAt
  have d : HasDerivAt (primitive (angular K) s c)
      ((deriv (angular K) x*c x+(angular K x-1)*(-s x))-
      (deriv (deriv (angular K)) x*s x+deriv (angular K) x*c x)) x :=
    ((dh.sub_const 1).mul (hc x)).sub
      ((hx (uIoc_subset_uIcc hx')).hasDerivAt.mul (hs x))
  rw [d.deriv,defect,radius]
  ring

lemma defect_left (h : UnitWidth K) (h₀ : angular K 0 = 1/2) {x : ℝ} (hx : x ∈ sector) :
    (∫ t in (0:ℝ)..x, sin t ∂defectMeasure K) =
    (angular K x-1)*cos x-deriv (angular K) x*sin x+1/2 := by
  rw [defect_primitive h le_rfl hx.2 hx.1 sin cos hasDerivAt_sin hasDerivAt_cos]
  simp only [primitive,h₀,cos_zero,sin_zero]
  ring

lemma defect_right (h : UnitWidth K) (hL : angular K L = 1/2) {x : ℝ} (hx : x ∈ sector) :
    (∫ t in x..L, sin (L-t) ∂defectMeasure K) =
    (angular K x-1)*cos (L-x)+deriv (angular K) x*sin (L-x)+1/2 := by
  have hs : ∀ t : ℝ, HasDerivAt (fun t => sin (L-t)) (-cos (L-t)) t := by
    intro t
    simpa using ((hasDerivAt_id' t).const_sub L).sin
  have hc : ∀ t : ℝ, HasDerivAt (fun t => -cos (L-t)) (-sin (L-t)) t := by
    intro t
    simpa using ((hasDerivAt_id' t).const_sub L).cos.fun_neg
  rw [defect_primitive h hx.1 le_rfl hx.2 (fun t => sin (L-t)) (fun t => -cos (L-t)) hs hc]
  simp only [primitive,hL,sub_self,cos_zero,sin_zero]
  ring

lemma defect_b (h : UnitWidth K) (h₀ : angular K 0 = 1/2) (hL : angular K L = 1/2) :
    (∫ t, b t ∂defectMeasure K) = 1/(4*S)-deriv (angular K) L := by
  rw [defect_full h]
  unfold b
  rw [intervalIntegral.integral_div,defect_left h h₀ L_mem,hL,cos_L,show sin L = S from rfl]
  have := S_pos
  field_simp
  ring

lemma defect_a (h : UnitWidth K) (h₀ : angular K 0 = 1/2) (hL : angular K L = 1/2) :
    (∫ t, a t ∂defectMeasure K) = 1/(4*S)+deriv (angular K) 0 := by
  rw [defect_full h]
  unfold a
  rw [intervalIntegral.integral_div,defect_right h hL zero_mem,h₀,sub_zero,cos_L,
    show sin L = S from rfl]
  have := S_pos
  field_simp
  ring

end Reuleaux
