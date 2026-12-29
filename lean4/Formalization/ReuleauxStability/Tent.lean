import Formalization.ReuleauxStability.Sector

/-! Integrating the Green kernel and fitting one normalized tent, (3.1)–(3.2). -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory

variable {s x : ℝ}

lemma G_integral (hs : s ∈ sector) : (∫ x in (0:ℝ)..L, G x s) = w s := by
  have co : Continuous (fun x => G x s) := by unfold G; fun_prop
  have l : (∫ x in (0:ℝ)..s, G x s) = (1 - cos s)*a s := by
    have eq : EqOn (fun x => G x s) (fun x => sin x*a s) (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      exact fun _ hx => G_left hx.2
    rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_mul_const,
        integral_sin,cos_zero]
  have r : (∫ x in s..L, G x s) = (1 - cos (L-s))*b s := by
    have eq : EqOn (fun x => G x s) (fun x => sin (L-x)*b s) (uIcc s L) := by
      rw [uIcc_of_le hs.2]
      intro x hx
      change G x s = _
      rw [G_right hx.1, a,b]; ring
    rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left sin L,integral_sin,sub_self,cos_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable 0 s) (co.intervalIntegrable s L),l,r,cos_a,cos_a (L-s),
    a_flip,b_flip,w,A]
  nlinarith only [sector_identity s]

def U (s x : ℝ) := G x s / (S*w s)
def residual (s x : ℝ) := U s x - A x

lemma U_left (hs : s ∈ innerSector) (h : x ≤ s) :
    U s x = sin x * ((1+A s) / sin s) := by
  have e : sin s * a s = S*w s*(1+A s) := by rw [← G_diag,G_left le_rfl]
  have h₀ := mul_pos S_pos (w_pos hs)
  have h₁ := sin_pos hs
  rw [U,G_left h, ← mul_div_assoc,div_eq_div_iff h₀.ne' h₁.ne']
  linear_combination sin x * e

lemma A_formula (s : ℝ) : A s = cos s + sin s/(2*S) := by
  rw [A,cos_a,sin_b]
  have := S_pos
  field_simp
  ring

lemma U_ratio (hs : s ∈ innerSector) :
    (1+A s)/sin s = cos (s/2)/sin (s/2) + 1/(2*S) := by
  have sh : 0 < sin (s/2) :=
    sin_pos ⟨by linarith [hs.1], by linarith [hs.2,L_pos]⟩
  have sn : sin s = 2*sin (s/2)*cos (s/2) := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using sin_two_mul (s/2)
  have cs : cos s = 2*cos (s/2)^2 - 1 := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using cos_two_mul (s/2)
  rw [A_formula,div_eq_iff (sin_pos hs).ne',add_mul,one_div,← div_eq_inv_mul]
  have e : cos (s/2)/sin (s/2)*sin s = 1+cos s := by
    rw [sn,cs]
    field_simp
    ring
  rw [e]
  ring

lemma residual_left (hs : s ∈ innerSector) (h : x ≤ s) :
    residual s x = sin (x-s/2)/sin (s/2) := by
  rw [residual,U_left hs h,U_ratio hs,A_formula,sin_sub]
  have sh : 0 < sin (s/2) :=
    sin_pos ⟨by linarith [hs.1], by linarith [hs.2,L_pos]⟩
  have := S_pos
  field_simp
  ring

lemma residual_flip (x s : ℝ) : residual (L-s) (L-x) = residual s x := by
  simp [residual,U,G_flip]

lemma slope_left (hs : s ∈ innerSector) (hx : x ∈ sector) (h : x ≤ s) :
    -1 ≤ residual s x ∧ residual s x ≤ 1 - √3*|x-s| := by
  rw [residual_left hs h,abs_of_nonpos (sub_nonpos.mpr h)]
  have sh : 0 < sin (s/2) :=
    sin_pos ⟨by linarith [hs.1], by linarith [hs.2,L_pos]⟩
  have sh' : sin (s/2) ≤ 1/2 := by
    rw [← sin_half]
    exact sin_mono ⟨by linarith [hs.1],by linarith [hs.2,L_pos]⟩ half_mem
      (by linarith [hs.2])
  constructor
  · rw [le_div_iff₀ sh,neg_one_mul,← sin_neg]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [hx.1,hs.1,hs.2,L_half_pi,pi_pos]
  · have e := sine_growth half_mem (x:=x-s/2) (y:=s/2)
        (by linarith [hs.2,hx.1]) (by linarith [hs.2]) (by linarith)
    rw [cos_half,S_eq] at e
    rw [div_le_iff₀ sh]
    nlinarith only [e,mul_le_mul_of_nonneg_left sh'
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg 3) (sub_nonpos.mpr h)))]

theorem residual_slope (hs : s ∈ innerSector) (hx : x ∈ sector) :
    -1 ≤ residual s x ∧ residual s x ≤ 1 - √3*|x-s| := by
  rcases le_total x s with h|h
  · exact slope_left hs hx h
  · have e := slope_left (flip_inner hs) (flip_mem hx) (by linarith)
    rw [residual_flip,show L-x-(L-s)=s-x by ring,abs_sub_comm] at e
    exact e

lemma residual_coarse (hs : s ∈ innerSector) (hx : x ∈ sector) :
    -1 ≤ residual s x ∧ residual s x ≤ 1 - |x-s| := by
  obtain ⟨l,r⟩ := residual_slope hs hx
  have e : 1 ≤ √3 := by nlinarith [sqrt_nonneg 3,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  exact ⟨l,by nlinarith only [r,mul_le_mul_of_nonneg_right e (abs_nonneg (x-s))]⟩

lemma G_residual (hs : s ∈ sector) (hx : x ∈ sector) :
    |G x s - A x*(S*w s)| ≤ S*w s := by
  rcases hs.1.eq_or_lt with h|h
  · subst s
    simp [G_right hx.1]
  rcases hs.2.eq_or_lt with e|e
  · subst s
    simp [G_left hx.2]
  have hi : s ∈ innerSector := ⟨h,e⟩
  have pos := mul_pos S_pos (w_pos hi)
  have le : |residual s x| ≤ 1 :=
    abs_le.mpr ⟨(residual_coarse hi hx).1, (residual_coarse hi hx).2.trans
      (sub_le_self _ (abs_nonneg _))⟩
  have id : G x s - A x*(S*w s) = residual s x * (S*w s) := by
    rw [residual,U,sub_mul,div_mul_cancel₀ _ pos.ne']
  rw [id,abs_mul,abs_of_pos pos]
  exact mul_le_of_le_one_left pos.le le

end Reuleaux
