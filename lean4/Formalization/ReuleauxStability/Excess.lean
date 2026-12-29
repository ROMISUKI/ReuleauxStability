import Formalization.ReuleauxStability.Area
import Formalization.ReuleauxStability.Representation

/-! Exact area excess. Pairing opposite normals reduces the area to
three integrals of the same form, with the middle sector reversed by π. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set

variable {K : Body}

def paired (K : Body) (x : ℝ) :=
  angular K x * radius K x + (1-angular K x)*(1-radius K x)

lemma radius_integrable (h : UnitWidth K) (s t : ℝ) :
    IntervalIntegrable (radius K) volume s t :=
  (h.derivative_ac s t).intervalIntegrable_deriv.add ((continuous_angular K).intervalIntegrable _ _)

lemma paired_integrable (h : UnitWidth K) (s t : ℝ) :
    IntervalIntegrable (paired K) volume s t := by
  have i := radius_integrable h s t
  exact (i.continuousOn_mul (continuous_angular K).continuousOn).add
    (((intervalIntegrable_const (c:=(1:ℝ))).sub i).continuousOn_mul
      (continuous_const.sub (continuous_angular K)).continuousOn)

lemma paired_area (h : UnitWidth K) :
    volume.real (K : Set ℂ) = (∫ x in (0:ℝ)..π, paired K x)/2 := by
  let F := fun x => angular K x * radius K x
  have i : ∀ s t, IntervalIntegrable F volume s t :=
    fun s t => (radius_integrable h _ _).continuousOn_mul (continuous_angular K).continuousOn
  have e : paired K = fun x => F x + F (x+π) := by
    funext x
    unfold paired F
    rw [h.angular_pi,h.radius_pi]
  rw [area_formula h,e,intervalIntegral.integral_add (i 0 π)
    ((IntervalIntegrable.comp_add_right_iff (c:=π)).mpr (i _ _)),
    intervalIntegral.integral_comp_add_right,zero_add,
    intervalIntegral.integral_add_adjacent_intervals (i 0 π) (i _ _),two_mul]

lemma paired_rotate (K : Body) (t x : ℝ) : paired (rotateBody K t) x = paired K (x+t) := by
  have r : radius (rotateBody K t) x = radius K (x+t) := by
    rw [radius,radius,angular_rotate,show deriv (angular (rotateBody K t)) = _
      from funext (deriv_rotate K t),deriv_comp_add_const]
  rw [paired,r,angular_rotate,paired]

lemma paired_pi (h : UnitWidth K) (x : ℝ) : paired K (x+π) = paired K x := by
  rw [paired,paired,h.angular_pi,h.radius_pi]
  ring

lemma paired_split (h : UnitWidth K) :
    (∫ x in (0:ℝ)..π, paired K x) =
      (∫ x in (0:ℝ)..L, paired K x) + (∫ x in (0:ℝ)..L, paired (arc₁ K) x) +
      (∫ x in (0:ℝ)..L, paired (arc₂ K) x) := by
  have e : paired (arc₁ K) = fun x => paired K (x+L) := by
    funext x
    rw [arc₁,paired_rotate,← add_assoc,paired_pi h]
  have f : paired (arc₂ K) = fun x => paired K (x+2*L) := funext (paired_rotate _ _)
  rw [e,f,intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    zero_add,zero_add,← two_mul L,show L+2*L=π by unfold L; ring,
    intervalIntegral.integral_add_adjacent_intervals (paired_integrable h _ _) (paired_integrable h _ _),
    intervalIntegral.integral_add_adjacent_intervals (paired_integrable h _ _) (paired_integrable h _ _)]

lemma base_integral : (∫ x in (0:ℝ)..L, H x) = L - √3/3 := by
  have e : EqOn H (fun x => 1 - cos (x-L/2)/√3) (uIcc 0 L) := by
    rw [uIcc_of_le L_pos.le]
    exact fun _ hx => (H_sector hx).1
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x => cos (x-L/2)/√3) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right cos,integral_cos,zero_sub,sin_neg,
    show L-L/2=L/2 by ring,sin_half]
  have : 0 < √3 := by positivity
  field_simp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma paired_sector (h : UnitWidth K) (h₀ : angular K 0 = 1/2) (hL : angular K L = 1/2) :
    (∫ x in (0:ℝ)..L, paired K x) =
      (L - √3/3) + 2*W (defectMeasure K) - 2*interaction (defectMeasure K) := by
  let u := fun x => angular K x - H x
  have cu : Continuous u := (continuous_angular K).sub (continuous_angular triangle)
  have e : EqOn (v (defectMeasure K)) u sector := fun _ hx => green_sector h h₀ hL hx
  have i : IntervalIntegrable (defect K) volume 0 L :=
    intervalIntegrable_const.sub (radius_integrable h _ _)
  have m : (∫ x in (0:ℝ)..L, u x) = W (defectMeasure K) := by
    rw [← integral_v h.defect_cap]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le L_pos.le]
    exact e.symm
  have m' : (∫ x in (0:ℝ)..L, defect K x*w x) = W (defectMeasure K) := by
    rw [W,defect_full h,defect_integral h le_rfl le_rfl L_pos.le]
  have q : (∫ x in (0:ℝ)..L, defect K x*u x) = interaction (defectMeasure K) := by
    rw [interaction,defect_full h,defect_integral h le_rfl le_rfl L_pos.le]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le L_pos.le]
    exact fun _ hx => congrArg (_ * ·) (e hx).symm
  have eq : EqOn (paired K)
      (fun x => H x + u x + defect K x*w x - 2*(defect K x*u x)) (uIcc 0 L) := by
    rw [uIcc_of_le L_pos.le]
    intro x hx
    simp only [paired,u,defect,w,H_weight hx]
    ring
  have i₀ : IntervalIntegrable H volume 0 L := (continuous_angular triangle).intervalIntegrable _ _
  have i₁ := cu.intervalIntegrable (μ:=volume) 0 L
  have i₂ := i.mul_continuousOn continuous_w.continuousOn
  have i₃ := (i.mul_continuousOn cu.continuousOn).const_mul 2
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_sub ((i₀.add i₁).add i₂) i₃,
    intervalIntegral.integral_add (i₀.add i₁) i₂,intervalIntegral.integral_add i₀ i₁,
    intervalIntegral.integral_const_mul,base_integral,m,m',q]
  ring

theorem area_excess (h : UnitWidth K) (n : Nodes K) :
    excess K = M (μ₀ K) (μ₁ K) (μ₂ K) - Q (μ₀ K) (μ₁ K) (μ₂ K) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := arc_nodes h n
  rw [excess,paired_area h,paired_split h,paired_sector h n.1 n.2.1,
    paired_sector (K:=arc₁ K) (h.rotate _) a b,paired_sector (K:=arc₂ K) (h.rotate _) c d]
  unfold M Q μ₀ μ₁ μ₂ L
  ring

end Reuleaux
