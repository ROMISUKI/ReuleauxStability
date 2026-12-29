import Formalization.ReuleauxStability.Excess

/-! Mixed area symmetry by one-dimensional integration by parts.
This yields Hausdorff continuity without a boundary smoothness assumption. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter

variable {K T : Body}

def mixed (K T : Body) := ∫ x in (0:ℝ)..2*π, angular K x * radius T x

lemma end_angular (h : UnitWidth K) :
    angular K (2*π) = angular K 0 ∧ deriv (angular K) (2*π) = deriv (angular K) 0 := by
  rw [show 2*π=0+π+π by ring,h.angular_pi,h.angular_pi,deriv_antipodal h,deriv_antipodal h]
  simp

lemma mixed_parts (h : UnitWidth K) (k : UnitWidth T) :
    mixed K T = -(∫ x in (0:ℝ)..2*π, deriv (angular K) x * deriv (angular T) x)
      + ∫ x in (0:ℝ)..2*π, angular K x * angular T x := by
  have u : AbsolutelyContinuousOnInterval (angular K) 0 (2*π) :=
    h.smooth.contDiffOn.absolutelyContinuousOnInterval
  have v := k.derivative_ac 0 (2*π)
  unfold mixed radius
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (v.intervalIntegrable_deriv.continuousOn_mul u.continuousOn)
    ((show Continuous (fun x => angular K x * angular T x) by fun_prop).intervalIntegrable _ _),
    u.integral_mul_deriv_eq_deriv_mul v,(end_angular h).1,(end_angular k).2,sub_self,zero_sub]

theorem mixed_symm (h : UnitWidth K) (k : UnitWidth T) : mixed K T = mixed T K := by
  rw [mixed_parts h k,mixed_parts k h]
  simp_rw [mul_comm (angular K _),mul_comm (deriv (angular K) _)]

lemma mixed_dist (K T : Body) {U : Body} (u : UnitWidth U) :
    |mixed K U - mixed T U| ≤ 2*π * dist K T := by
  have i := radius_integrable u 0 (2*π)
  rw [mixed,mixed,← intervalIntegral.integral_sub
    (i.continuousOn_mul (continuous_angular K).continuousOn)
    (i.continuousOn_mul (continuous_angular T).continuousOn),← Real.norm_eq_abs]
  have e : 2*π * dist K T = dist K T * |2*π-0| := by
    rw [sub_zero,abs_of_pos (by positivity),mul_comm]
  rw [e]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [u.radius_bounds] with x hx _
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans
    (supp_dist K T (normal_norm x))

theorem excess_dist (h : UnitWidth K) (k : UnitWidth T) :
    |excess K - excess T| ≤ 2*π*dist K T := by
  have a := mixed_dist K T h
  have b := mixed_dist K T k
  rw [mixed_symm k h] at a
  rw [excess,excess,area_formula h,area_formula k]
  change |mixed K K/2-_-(mixed T T/2-_)| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).1],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).2]⟩

lemma excess_continuous : ContinuousOn excess {K | UnitWidth K} := by
  apply (show LipschitzOnWith ⟨2*π,by positivity⟩ excess _ from ?_).continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro K h T k
  rw [Real.dist_eq]
  exact excess_dist h k

lemma width_closed : IsClosed {K | UnitWidth K} := by
  have c : ∀ u : ℂ, ‖u‖ = 1 → Continuous (fun K => supp K u) := by
    intro u hu
    apply (show LipschitzWith 1 (fun K => supp K u) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro K T
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact supp_dist K T hu
  simp only [UnitWidth,ofPred_forall]
  exact isClosed_iInter (fun u => isClosed_iInter (fun hu =>
    isClosed_eq ((c _ hu).add (c _ (by rwa [norm_neg]))) continuous_const))

lemma d_continuous : Continuous d := (orbit_lipschitz triangle).continuous

end Reuleaux
