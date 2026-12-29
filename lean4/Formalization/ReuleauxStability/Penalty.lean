import Formalization.ReuleauxStability.Cubic

/-! Projections of the two endpoint directions on their optimal common
normal, and a finite-scale estimate for the two positive peaks. -/
noncomputable section
namespace Reuleaux
open Real Set

lemma leading_le : leading ≤ 2 := by
  rw [leading_eq]; linarith [kappa_le]
lemma leading_sq : leading^2 = 4/3 := by
  rw [leading,div_pow,sq_sqrt (by norm_num)]; norm_num

def dir (X Y : ℝ) := (2*X+Y)/(2*N X Y)
def rate (u : ℝ) := (kappa+leading*u)/2
def reduction (X Y T : ℝ) :=
  (rate (dir X Y)*X+rate (dir Y X)*Y)*T/2

variable {X Y T ρ x u H : ℝ}

lemma N_swap (X Y : ℝ) : N Y X = N X Y := by
  rw [N,N,show Y^2+Y*X+X^2=X^2+X*Y+Y^2 by ring]

lemma dir_bounds (p : 0 < X) (q : 0 < Y) : 0 ≤ dir X Y ∧ dir X Y ≤ 1 := by
  have n : 0 < N X Y := by unfold N; positivity
  rw [dir,div_le_iff₀ (by positivity),one_mul]
  exact ⟨by positivity,by nlinarith [norm_sq p.le q.le]⟩

lemma project_dirs (p : 0 < X) (q : 0 < Y) (hx : x ∈ sector) :
    a x*dir X Y+b x*dir Y X ≤ 1 := by
  have n : 0 < N X Y := by unfold N; positivity
  have e := Reuleaux.support p.le q.le (a_bounds hx).1 (b_bounds hx).1
  rw [show N (a x) (b x)=1 by unfold N; rw [sector_identity,sqrt_one]] at e
  rw [dir,dir,N_swap X Y,← mul_div_assoc,← mul_div_assoc,← add_div,
    div_le_iff₀ (by positivity)]
  linarith only [e,norm_sq p.le q.le]

lemma reduction_B (p : 0 < X) (q : 0 < Y) (T : ℝ) :
    leading * reduction X Y T = T*B X Y := by
  have n : 0 < N X Y := by unfold N; positivity
  have e : dir X Y*X+dir Y X*Y = N X Y := by
    rw [dir,dir,N_swap X Y,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
      div_eq_iff (by positivity)]
    linarith only [norm_sq p.le q.le]
  have a : leading*kappa = 2/3 := by
    have s := leading_sq
    rw [leading_eq] at s ⊢; linarith
  unfold reduction rate B
  linarith only [congrArg (fun t => t*T) e,congrArg (fun t => t*(X+Y)*T) a,
    congrArg (fun t => t*(dir X Y*X+dir Y X*Y)*T) leading_sq]

lemma rate_bounds (hu : 0 ≤ u) (bu : u ≤ 1) : 0 ≤ rate u ∧ rate u ≤ 2 := by
  unfold rate
  exact ⟨by linarith [kappa_pos,mul_nonneg leading_pos.le hu],
    by linarith [kappa_le,leading_le,mul_le_of_le_one_right leading_pos.le bu]⟩

lemma rate_cost (hu : 0 ≤ u) (bu : u ≤ 1) (p : 0 ≤ X) (q : X ≤ ρ) (t : 0 ≤ T) :
    0 ≤ rate u*X*T ∧ rate u*X*T ≤ 2*ρ*T := by
  have r := rate_bounds hu bu
  exact ⟨mul_nonneg (mul_nonneg r.1 p) t,
    mul_le_mul_of_nonneg_right (mul_le_mul r.2 q p (by norm_num)) t⟩

lemma sine_approx (hx : x ∈ sector) (q : x ≤ ρ) (r : ρ ≤ 1) :
    a x ≤ 1-kappa*x+ρ^2 ∧ leading*x-2*ρ^2 ≤ b x ∧ b x ≤ 2*ρ := by
  have e := small_sine hx.1 (q.trans r)
  have u := pow_le_pow_left₀ hx.1 q 2
  have w : b x = leading*sin x := by rw [b,leading_eq,kappa]; ring
  rw [a_formula,w]
  exact ⟨by linarith [cos_le_one x,mul_le_of_le_one_left e.1 kappa_le],
    by linarith [mul_le_mul_of_nonneg_right leading_le e.1],
    by linarith [mul_le_mul_of_nonneg_right leading_le (sin_nonneg hx),e.1]⟩

lemma small_peak (hx : x ∈ sector) (q : x ≤ ρ) (r : ρ ≤ 1/8)
    (t : 0 ≤ T) (hu : 0 ≤ u) (bu : u ≤ 1) (i : 0 ≤ H) (j : H ≤ 2*ρ*T)
    {D : ℝ} (m : 0 ≤ D) :
    a x*(T/2+D-H) - b x*(u*(T/2-H)) ≤
      T/2-H + D-rate u*x*T + 10*ρ^2*T := by
  obtain ⟨a₁,b₁,b₂⟩ := sine_approx hx q (by linarith)
  have z := hx.1.trans q
  have e := mul_le_mul_of_nonneg_right a₁ (show 0 ≤ T/2 by positivity)
  have f := mul_le_mul_of_nonneg_right b₁ (show 0 ≤ u*(T/2) by positivity)
  have g := mul_le_mul (show 1-a x ≤ 2*ρ by linarith [(a_drop hx).2]) j i (by positivity)
  have y := mul_le_mul b₂ ((mul_le_of_le_one_left i bu).trans j) (mul_nonneg hu i) (by positivity)
  unfold rate
  linarith only [e,f,g,y,mul_le_of_le_one_left m (a_bounds hx).2,
    mul_le_of_le_one_left (mul_nonneg (sq_nonneg ρ) t) bu,mul_nonneg (sq_nonneg ρ) t]

lemma peak_bound (hx : x ∈ sector) (hX : X ∈ sector) (q : X ≤ ρ) (r : ρ ≤ 1/8)
    (t : 0 ≤ T) (hu : 0 ≤ u) (bu : u ≤ 1) (i : 0 ≤ H) (j : H ≤ 2*ρ*T) :
    a x*(T/2+rate u*X*T-H) - b x*(u*(T/2-H)) ≤
      T/2-H + 10*ρ^2*T + 2*max (X-x) 0*T := by
  have m := rate_cost hu bu hX.1 q t
  rcases le_total x X with w|w
  · rw [max_eq_left (sub_nonneg.mpr w)]
    linarith only [small_peak hx (w.trans q) r t hu bu i j m.1,
      mul_le_mul_of_nonneg_right (rate_bounds hu bu).2 (mul_nonneg (sub_nonneg.mpr w) t)]
  · have y : 0 ≤ T/2-H := by linarith [mul_le_mul_of_nonneg_right r t]
    have b₁ : b X ≤ b x := div_le_div_of_nonneg_right (sin_mono hX hx w) S_pos.le
    rw [max_eq_right (sub_nonpos.mpr w)]
    linarith only [small_peak hX q r t hu bu i j m.1,
      mul_le_mul_of_nonneg_right (a_anti hX hx w) (show 0 ≤ T/2+rate u*X*T-H by linarith [m.1]),
      mul_le_mul_of_nonneg_right b₁ (mul_nonneg hu y)]

end Reuleaux
