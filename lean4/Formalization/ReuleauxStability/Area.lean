import Formalization.ReuleauxStability.Sections

/-! The area formula for nonsmooth constant-width bodies, using the
two continuous graphs over the real projection. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set

variable {K : Body} {t : ℝ}

lemma graph_integral (h : UnitWidth K) {a b : ℝ} (ab : a ≤ b)
    {g : ℝ → ℝ} (cg : Continuous g) (e : ∀ t ∈ Icc a b, g (X K t) = Y K t) :
    (∫ t in a..b, deriv (X K) t * Y K t) = ∫ x in X K a..X K b, g x := by
  let F := fun u => ∫ x in X K a..u, g x
  have d : ∀ x, HasDerivAt F (g x) x := fun x =>
    (cg.integral_hasStrictDerivAt _ _).hasDerivAt
  have c : ContDiff ℝ 1 F := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (d x).differentiableAt,?_⟩
    rwa [show deriv F = g from funext (fun x => (d x).deriv)]
  obtain ⟨C,lip⟩ := (c.contDiffOn (s:=spanX K)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  have ac : AbsolutelyContinuousOnInterval (X K) a b :=
    h.X_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have comp := lip.comp_absolutelyContinuousOnInterval (fun x _ => X_range K x) ac
  have z : F (X K a) = 0 := intervalIntegral.integral_same
  have r := comp.integral_deriv_eq_sub
  rw [Function.comp_apply,Function.comp_apply,z,sub_zero] at r
  refine Eq.trans ?_ r
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ac.ae_differentiableAt] with x hx hx'
  have xx := uIoc_subset_uIcc hx'
  have dx := (d (X K x)).comp x (hx xx).hasDerivAt
  rw [uIcc_of_le ab] at xx
  rw [dx.deriv,e _ xx,mul_comm]

lemma area_line (h : UnitWidth K) :
    volume.real (K : Set ℂ) = -(∫ t in (0:ℝ)..2*π, deriv (X K) t * Y K t) := by
  obtain ⟨g,f,cg,cf,eg,ef,s⟩ := section_graphs h
  have i : ∀ a b, IntervalIntegrable (fun t => deriv (X K) t * Y K t) volume a b := by
    intro a b
    exact (h.X_lip.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
      ).mul_continuousOn h.Y_lip.continuous.continuousOn
  rw [vertical_area K s,intervalIntegral.integral_sub (cg.intervalIntegrable _ _)
    (cf.intervalIntegrable _ _),← intervalIntegral.integral_add_adjacent_intervals (i 0 π) (i π _),
    graph_integral h pi_pos.le cg eg,graph_integral h (by linarith [pi_pos]) cf ef,
    X_end,intervalIntegral.integral_symm (X K 0) (X K π)]
  ring

lemma angular_XY (K : Body) (t : ℝ) :
    angular K t = X K t * cos t + Y K t * sin t := by
  rw [angular,supp_contact,normal_inner]; rfl

lemma UnitWidth.coordinates (h : UnitWidth K) :
    X K = (fun t => angular K t*cos t - deriv (angular K) t*sin t) ∧
    Y K = (fun t => angular K t*sin t + deriv (angular K) t*cos t) := by
  have e : ∀ t, deriv (angular K) t = X K t * (-sin t) + Y K t * cos t := by
    intro t
    rw [(h.angular_deriv t).deriv,tangentSupport,normal_inner,cos_add_pi_div_two,sin_add_pi_div_two]
    rfl
  constructor
  · funext t
    rw [angular_XY,e]
    linear_combination -X K t * sin_sq_add_cos_sq t
  · funext t
    rw [angular_XY,e]
    linear_combination -Y K t * sin_sq_add_cos_sq t

lemma UnitWidth.velocity (h : UnitWidth K) (dt : DifferentiableAt ℝ (deriv (angular K)) t) :
    deriv (X K) t = -radius K t * sin t ∧ deriv (Y K) t = radius K t * cos t := by
  have d := (h.angular_deriv t).differentiableAt.hasDerivAt
  have c := hasDerivAt_cos t
  have s := hasDerivAt_sin t
  constructor
  · rw [h.coordinates.1,((d.fun_mul c).fun_sub (dt.hasDerivAt.fun_mul s)).deriv,radius]
    ring
  · rw [h.coordinates.2,((d.fun_mul s).fun_add (dt.hasDerivAt.fun_mul c)).deriv,radius]
    ring

theorem area_formula (h : UnitWidth K) :
    volume.real (K : Set ℂ) = (∫ t in (0:ℝ)..2*π, angular K t * radius K t)/2 := by
  have u : AbsolutelyContinuousOnInterval (X K) 0 (2*π) :=
    h.X_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have v : AbsolutelyContinuousOnInterval (Y K) 0 (2*π) :=
    h.Y_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have eq : (∫ t in (0:ℝ)..2*π, angular K t * radius K t) =
      ∫ t in (0:ℝ)..2*π, X K t*deriv (Y K) t - deriv (X K) t*Y K t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(h.derivative_ac 0 (2*π)).ae_differentiableAt] with t dt hx
    obtain ⟨e,f⟩ := h.velocity (dt (uIoc_subset_uIcc hx))
    rw [angular_XY,e,f]
    ring
  rw [area_line h,eq,intervalIntegral.integral_sub
    (v.intervalIntegrable_deriv.continuousOn_mul u.continuousOn)
    (u.intervalIntegrable_deriv.mul_continuousOn v.continuousOn),
    u.integral_mul_deriv_eq_deriv_mul v,X_end,Y_end]
  ring

lemma motion_volume (g : Motion) : MeasurePreserving g volume volume := by
  have e : (g : ℂ → ℂ) = (fun x => x + g 0) ∘ g.toRealLinearIsometryEquiv := by
    funext x
    rw [Function.comp_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_add_cancel]
  rw [e]
  exact (measurePreserving_add_right volume _).comp g.toRealLinearIsometryEquiv.measurePreserving

theorem moved_area (K : Body) (g : Motion) :
    volume.real (moved K g : Set ℂ) = volume.real (K : Set ℂ) := by
  have e := (motion_volume g).measure_preimage (moved K g).isCompact.measurableSet.nullMeasurableSet
  change volume (g ⁻¹' (g '' (K : Set ℂ))) = _ at e
  rw [preimage_image_eq _ g.injective] at e
  exact congrArg ENNReal.toReal e.symm

lemma moved_excess (K : Body) (g : Motion) : excess (moved K g) = excess K := by
  rw [excess,moved_area,excess]

end Reuleaux
