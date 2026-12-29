import Formalization.ReuleauxStability.Triangle
import Formalization.ReuleauxStability.Motion

/-! The linear part of rigid motion and a uniform quadratic remainder.
The derivative on the closed first sector is computed using its contact
point, including at the two switches. -/
noncomputable section
namespace Reuleaux
open Real Set Metric
open scoped RealInnerProductSpace

def slopeUnit : ℝ := 1/(2*√3)
def tangent (φ : ℝ) (p : ℂ) (x : ℝ) := ⟪normal x,p⟫ + φ * deriv H x

lemma slopeUnit_pos : 0 < slopeUnit := by unfold slopeUnit; positivity
lemma slopeUnit_lower : 1/4 ≤ slopeUnit := by
  rw [slopeUnit,le_div_iff₀ (by positivity : 0 < 2*√3)]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma triangle_contact {x : ℝ} (hx : x ∈ sector) :
    contact triangle (normal x) = vertex + normal x := by
  have e : H x = ⟪normal x,vertex + normal x⟫ := by
    apply supp_eq (arc_mem hx)
    intro y hy
    rw [inner_add_right,real_inner_self_eq_norm_sq,normal_norm,one_pow]
    exact disk_support (normal_norm x) hy.1.1
  have b := triangle_width.quadratic (normal_norm x) (arc_mem hx)
  rw [inner_sub_right,← supp_contact,← e] at b
  change _ ≤ 2*(H x - H x) at b
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

lemma H_deriv_sector {x : ℝ} (hx : x ∈ sector) :
    deriv H x = slopeUnit * (b x - a x) := by
  rw [H,(triangle_width.angular_deriv x).deriv,tangentSupport,triangle_contact hx,
    inner_add_right,normal_dot,show x-(x+π/2)=-(π/2) by ring,cos_neg,cos_pi_div_two,
    add_zero,vertex,real_inner_smul_right,normal_dot,show L/2-(x+π/2)= L/2-x-π/2 by ring,
    cos_sub_pi_div_two,sin_sub,sin_half,cos_half,cos_a,sin_b,slopeUnit]
  have h : S*(S*b x) = 3/4*b x := by rw [← mul_assoc,← sq,S_sq]
  rw [h]
  ring

lemma H_deriv_shift (x : ℝ) : deriv H (x+L) = -deriv H x := by
  have e : (fun t => H (t+L)) = (fun t => 1 - H t) := funext H_shift
  have h := congrArg (fun f => deriv f x) e
  simpa only [deriv_comp_add_const,deriv_const_sub] using h

lemma H_deriv_two (x : ℝ) : deriv H (x+2*L) = deriv H x := by
  rw [show x+2*L=x+L+L by ring,H_deriv_shift,H_deriv_shift,neg_neg]

lemma H_deriv_zero : deriv H 0 = -slopeUnit := by simp [H_deriv_sector zero_mem]
lemma H_deriv_L : deriv H L = slopeUnit := by simp [H_deriv_sector L_mem]
lemma H_deriv_twoL : deriv H (2*L) = -slopeUnit := by
  simpa [H_deriv_zero] using H_deriv_two 0

lemma normal_interp (x z : ℝ) :
    normal (z+x) = a x • normal z + b x • normal (z+L) := by
  rw [normal_add,normal_sector x,mul_add,mul_smul_comm,mul_smul_comm,mul_one,normal_add]

lemma tangent_interp (φ : ℝ) (p : ℂ) {z x : ℝ} (hx : x ∈ sector)
    (hz : z = 0 ∨ z = L ∨ z = 2*L) :
    tangent φ p (z+x) = a x*tangent φ p z + b x*tangent φ p (z+L) := by
  unfold tangent
  rw [normal_interp,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  suffices e : deriv H (z+x) = a x * deriv H z + b x * deriv H (z+L) by rw [e]; ring
  rcases hz with rfl|rfl|rfl
  · rw [zero_add,zero_add,H_deriv_zero,H_deriv_L,H_deriv_sector hx]; ring
  · rw [add_comm L x,H_deriv_shift,H_deriv_shift L,H_deriv_L,H_deriv_sector hx]; ring
  · rw [add_comm (2*L) x,H_deriv_two,H_deriv_shift,H_deriv_twoL,H_deriv_sector hx]; ring

lemma tangent_pi (φ : ℝ) (p : ℂ) (x : ℝ) : tangent φ p (x+π) = -tangent φ p x := by
  have d : deriv H (x+π) = -deriv H x := by
    rw [show x+π = x+2*L+L by unfold L; ring,H_deriv_shift,H_deriv_two]
  rw [tangent,tangent,normal_pi,inner_neg_left,d]
  ring

lemma H_differentiable : Differentiable ℝ H :=
  fun x => (triangle_width.angular_deriv x).differentiableAt

lemma shift_mvt (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x φ : ℝ) :
    ∃ z, |z-x| ≤ |φ| ∧ f (x+φ) - f x = deriv f z * φ := by
  rcases lt_trichotomy 0 φ with p|p|p
  · obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f (show x < x+φ by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    rw [add_sub_cancel_left,eq_div_iff p.ne'] at e
    exact ⟨z,abs_le.mpr ⟨by linarith [hz.1,le_abs_self φ],
      by linarith [hz.2,le_abs_self φ]⟩,e.symm⟩
  · subst φ; exact ⟨x,by simp,by simp⟩
  · obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f (show x+φ < x by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    rw [show x-(x+φ) = -φ by ring,eq_div_iff (neg_ne_zero.mpr p.ne)] at e
    exact ⟨z,abs_le.mpr ⟨by linarith [hz.1,neg_le_abs φ],
      by linarith [hz.2,abs_nonneg φ]⟩,by linarith⟩

theorem tangent_remainder : ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ) (p : ℂ) (x : ℝ),
    |angular (moved triangle (place φ p)) x - H x - tangent φ p x| ≤ C*φ^2 := by
  obtain ⟨C,hC,b⟩ := triangle_width.derivative_lipschitz
  refine ⟨C,hC,fun φ p x => ?_⟩
  obtain ⟨z,hz,e⟩ := shift_mvt H H_differentiable x φ
  have le : |deriv H z-deriv H x| ≤ C*|φ| :=
    (b z x).trans (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hz) hC.le)
  rw [place_support,tangent]
  change |H (x+φ) + _ - _ - _| ≤ _
  rw [show H (x+φ) + ⟪normal x,p⟫ - H x - (⟪normal x,p⟫ + φ * deriv H x) =
    (deriv H z-deriv H x)*φ by linarith,abs_mul]
  exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans_eq
    (by rw [mul_assoc,← sq,sq_abs])

end Reuleaux
