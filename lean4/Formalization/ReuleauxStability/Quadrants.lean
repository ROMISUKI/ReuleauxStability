import Formalization.ReuleauxStability.Continuity

/-! The one-dimensional quadratic inequality needed in §7. Subtracting
a translation interpolates the two coordinate normals. This gives zeros
every π/2; completing a square on each quadrant then suffices. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set

def energyDiff (f : ℝ → ℝ) (x : ℝ) := f x^2 - deriv f x^2

lemma continuous_energyDiff {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : Continuous (energyDiff f) := by
  have d := (contDiff_one_iff_deriv.mp h).2
  unfold energyDiff
  exact (h.continuous.pow 2).sub (d.pow 2)

lemma quadrant_bound {a b : ℝ} (len : b-a = π/2) {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    (ha : f a = 0) (hb : f b = 0) : (∫ x in a..b, energyDiff f x) ≤ 0 := by
  let m := (a+b)/2
  let u := fun x : ℝ => (x-m) + (x-m)^3
  let F := fun x => u x * f x^2
  have cu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have cF : ContDiff ℝ 1 F := cu.mul (h.pow 2)
  have dF := contDiff_one_iff_deriv.mp cF
  have di := dF.2.intervalIntegrable (μ:=volume) a b
  have e : (∫ x in a..b, deriv F x) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => dF.1 x) di]
    simp [F,ha,hb]
  have ab : a ≤ b := by linarith [pi_pos]
  rw [← e]
  apply intervalIntegral.integral_mono_on ab ((continuous_energyDiff h).intervalIntegrable _ _) di
  intro x hx
  have dx := (hasDerivAt_id' x).sub_const m
  have du : HasDerivAt u (1+3*(x-m)^2) x := by
    simpa using dx.fun_add (dx.fun_pow 3)
  have df := ((contDiff_one_iff_deriv.mp h).1 x).hasDerivAt
  have r : |x-m| ≤ 4/5 := by
    unfold m
    exact abs_le.mpr ⟨by linarith [pi_lt_d2,hx.1],by linarith [pi_lt_d2,hx.2]⟩
  have t : 1+(x-m)^2 ≤ 5/3 := by
    nlinarith [sq_abs (x-m),abs_nonneg (x-m)]
  have p : (1+(x-m)^2)^2 ≤ 3 := by nlinarith [sq_nonneg (x-m)]
  have z : u x^2 ≤ 3*(x-m)^2 := by
    rw [show u x = (1+(x-m)^2)*(x-m) by unfold u; ring,mul_pow]
    exact mul_le_mul_of_nonneg_right p (sq_nonneg _)
  change energyDiff f x ≤ deriv (fun x => u x * f x^2) x
  rw [(du.fun_mul (df.fun_pow 2)).deriv,energyDiff]
  norm_num
  nlinarith only [sq_nonneg (deriv f x+u x*f x),
    mul_le_mul_of_nonneg_right z (sq_nonneg (f x))]

lemma four_quadrants {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    (anti : ∀ t, f (t+π) = -f t) (h₀ : f 0 = 0) (h₁ : f (π/2) = 0) :
    (∫ t in (0:ℝ)..2*π, energyDiff f t) ≤ 0 := by
  have h₂ : f π = 0 := by simpa [h₀] using anti 0
  have h₃ : f (π/2+π) = 0 := by rw [anti,h₁,neg_zero]
  have h₄ : f (2*π) = 0 := by rw [two_mul,anti,h₂,neg_zero]
  have i := (continuous_energyDiff h).intervalIntegrable (μ:=volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 π) (i π _),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (π/2)) (i (π/2) π),
    ← intervalIntegral.integral_add_adjacent_intervals (i π (π/2+π)) (i (π/2+π) _)]
  exact add_nonpos (add_nonpos (quadrant_bound (by ring) h h₀ h₁) (quadrant_bound (by ring) h h₁ h₂))
    (add_nonpos (quadrant_bound (by ring) h h₂ h₃) (quadrant_bound (by ring) h h₃ h₄))

def mixedIntegrand (K T : Body) (x : ℝ) :=
  angular K x * angular T x - deriv (angular K) x * deriv (angular T) x

variable {K T : Body}

lemma mixed_integrable (h : UnitWidth K) (k : UnitWidth T) :
    IntervalIntegrable (mixedIntegrand K T) volume 0 (2*π) := by
  have a := (contDiff_one_iff_deriv.mp h.smooth).2
  have b := (contDiff_one_iff_deriv.mp k.smooth).2
  exact (((continuous_angular K).mul (continuous_angular T)).sub
    (a.mul b)).intervalIntegrable _ _

lemma mixed_integral (h : UnitWidth K) (k : UnitWidth T) :
    (∫ x in (0:ℝ)..2*π, mixedIntegrand K T x) = mixed K T := by
  have a := (contDiff_one_iff_deriv.mp h.smooth).2
  have b := (contDiff_one_iff_deriv.mp k.smooth).2
  unfold mixedIntegrand
  rw [mixed_parts h k,intervalIntegral.integral_sub
    ((show Continuous (fun x => angular K x * angular T x) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => deriv (angular K) x * deriv (angular T) x) by fun_prop).intervalIntegrable _ _)]
  ring

lemma mixed_min (h : UnitWidth K) (k : UnitWidth T) (h₀ : angular K 0 = angular T 0)
    (h₁ : angular K (π/2) = angular T (π/2)) :
    mixed K K + mixed T T ≤ 2*mixed K T := by
  let f := fun t => angular K t-angular T t
  have c : ContDiff ℝ 1 f := h.smooth.sub k.smooth
  have anti : ∀ t, f (t+π) = -f t := by
    intro t
    unfold f
    rw [h.angular_pi,k.angular_pi]
    ring
  have r := four_quadrants c anti (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁)
  have e : energyDiff f = fun x => mixedIntegrand K K x + mixedIntegrand T T x -
      2*mixedIntegrand K T x := by
    funext x
    unfold energyDiff f mixedIntegrand
    rw [deriv_fun_sub (h.angular_deriv x).differentiableAt (k.angular_deriv x).differentiableAt]
    ring
  rw [e,intervalIntegral.integral_sub ((mixed_integrable h h).add (mixed_integrable k k))
    ((mixed_integrable h k).const_mul 2),
    intervalIntegral.integral_add (mixed_integrable h h) (mixed_integrable k k),
    intervalIntegral.integral_const_mul,mixed_integral h h,mixed_integral k k,
    mixed_integral h k] at r
  exact sub_nonpos.mp r

lemma translated_mixed (h : UnitWidth K) (p : ℂ) (T : Body) :
    mixed T (moved K (place 0 p)) = mixed T K := by
  have e : angular (moved K (place 0 p)) = fun x => angular K x + harmonic p x := by
    funext x; rw [place_support,add_zero]; rfl
  have q : deriv (angular (moved K (place 0 p))) =
      fun x => deriv (angular K) x + deriv (harmonic p) x := by
    funext x
    rw [e]
    exact deriv_fun_add (h.angular_deriv x).differentiableAt (sinusoid_deriv p x).differentiableAt
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(h.derivative_ac 0 (2*π)).ae_differentiableAt] with x hx hx'
  have u := hx (uIoc_subset_uIcc hx')
  rw [radius,radius,q,e]
  rw [(u.hasDerivAt.fun_add (harmonic_second p x)).deriv]
  ring

lemma mixed_self (h : UnitWidth K) : mixed K K = 2*volume.real (K : Set ℂ) := by
  rw [area_formula h,mixed]; ring

theorem area_tangent_bound (h : UnitWidth K) (k : UnitWidth T) :
    excess K - excess T ≤ mixed K T - mixed T T := by
  let p : ℂ := ⟨angular T 0-angular K 0,angular T (π/2)-angular K (π/2)⟩
  have a : angular (moved K (place 0 p)) 0 = angular T 0 := by
    rw [place_support,normal_inner]
    simp [p]
  have b : angular (moved K (place 0 p)) (π/2) = angular T (π/2) := by
    rw [place_support,normal_inner]
    simp [p]
  have w := h.move (place 0 p)
  have r := mixed_min w k a b
  rw [mixed_self w,moved_area,mixed_self k,mixed_symm w k,translated_mixed h p,mixed_symm k h] at r
  rw [excess,excess,mixed_self k]
  linarith

end Reuleaux
