import Formalization.ReuleauxStability.Tails

/-! §5, lines 658–665. The cost of a retained incident tail at a
positive peak. All angles on either side are measured outwards. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set

variable {μ : Measure ℝ} {s t x y δ R V H : ℝ}

lemma distant_kernel (hx : x ∈ sector) (hy : y ∈ innerSector) (p : 0 < t) (l : t ≤ y) :
    G x y ≤ x*(2/t+kappa)*(S*w y) := by
  have i := Ioo_subset_Icc_self hy
  have j : y/2 ∈ innerSector := ⟨half_pos hy.1,(half_lt_self hy.1).trans hy.2⟩
  have e := sine_growth (Ioo_subset_Icc_self j) (neg_nonpos.mpr j.1.le) le_rfl j.1.le
  rw [sin_zero] at e
  have b : (1+A y)/sin y ≤ 2/t+kappa := by
    rw [U_ratio hy]
    apply add_le_add_left
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) p l)
    rw [div_le_div_iff₀ (sin_pos j) hy.1]
    linarith only [e]
  have q : sin y * a y = S*w y*(1+A y) := by rw [← G_diag,G_left le_rfl]
  have r : a y ≤ (2/t+kappa)*(S*w y) := by
    have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sin_pos hy)).mp b)
      (mul_pos S_pos (w_pos hy)).le
    apply le_of_mul_le_mul_left _ (sin_pos hy)
    linarith only [q,v]
  rw [G_comm,mul_assoc]
  exact (G_major i hx).trans (mul_le_mul (sin_le hx.1) r (a_bounds i).1 hx.1)

lemma distant_potential (h : μ ≤ box L) (f : ∀ᵐ y ∂μ, t ≤ y)
    (hx : x ∈ sector) (p : 0 < t) :
    v μ x ≤ x*(2/t+kappa)*E μ := by
  rw [v,E,W,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (integrable_sector h (by unfold G; fun_prop))
    (((integrable_sector h continuous_w).const_mul _).const_mul _)
  filter_upwards [ae_inner h,f] with y u l
  exact distant_kernel hx u p l

lemma Window.retained_rise (u : Window s δ) (h : μ ≤ box L)
    (f : ∀ᵐ y ∂μ, R*s ≤ y) (p : 1 < R) (q : W μ ≤ s^3/6)
    (hx : x ∈ sector) (l : (1-δ)*s ≤ x) :
    v μ x ≤ 2*E μ/R + δ*s^3 + (x-(1-δ)*s)*(3/8*s^2) := by
  have r := u.pos
  have i := zero_lt_one.trans p
  have e := (E_le_W h).trans q
  have n := E_nn h
  have a : (2/(R*s)+kappa)*E μ ≤ 3/8*s^2 := by
    have t := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) r
      (le_mul_of_one_le_left r.le p.le)
    have m := mul_le_mul (add_le_add t kappa_le) e n (by positivity)
    apply m.trans
    rw [add_mul,one_mul,show 2/s*(s^3/6) = s^2/3 by field_simp; norm_num]
    linarith only [mul_le_mul_of_nonneg_right (u.size.trans u.bound) (sq_nonneg s),sq_nonneg s]
  have b : s*((2/(R*s)+kappa)*E μ) ≤ 2*E μ/R + δ*s^3 := by
    rw [add_mul,mul_add,show s*(2/(R*s)*E μ) = 2*E μ/R by field_simp]
    exact add_le_add_right (mul_le_mul u.size
      ((mul_le_of_le_one_left n kappa_le).trans (by linarith [pow_nonneg r.le 3]))
      (mul_nonneg kappa_pos.le n) u.tol.le) _
  have c := distant_potential h f hx (mul_pos i r)
  rw [mul_assoc] at c
  linarith only [c,b,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr l),
    mul_nonneg (mul_nonneg u.tol.le r.le)
      (mul_nonneg (add_nonneg (by positivity : 0 ≤ 2/(R*s)) kappa_pos.le) n)]

private lemma growth (h : x ∈ sector) (k : y ∈ sector) (l : x ≤ y) :
    (y-x)/2 ≤ b y-b x := by
  have m := sine_growth L_mem (by linarith [h.1,L_pos]) k.2 l
  rw [cos_L,sin_b,sin_b] at m
  apply le_of_mul_le_mul_left _ S_pos
  linarith only [m,mul_le_of_le_one_left (sub_nonneg.mpr l) S_upper.le]

lemma Window.retained_slope (u : Window s δ) (hx : x ∈ sector) (l : (1-δ)*s ≤ x)
    (i : s^2/2-3*δ*s^2 ≤ V) (j : S*s^2/2-5*δ*s^2 ≤ H) :
    (1+kappa)*s^3/2-81*δ*s^3 + (x-(1-δ)*s)*(3/8*s^2) ≤ (1-a x)*V+b x*H := by
  have r := u.pos
  have d : 0 ≤ 1-δ := by linarith [u.bound]
  have m : (1-δ)*s ∈ sector := ⟨mul_nonneg d r.le,l.trans hx.2⟩
  have z := u.slope m d (by linarith [u.tol]) le_rfl i j
  have a₁ : (x-(1-δ)*s)/2 ≤ a ((1-δ)*s)-a x := by
    have t := growth (flip_mem hx) (flip_mem m) (sub_le_sub_left l L)
    rw [b_flip,b_flip] at t
    linarith only [t]
  have f := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have o := mul_le_mul_of_nonneg_right S_lower.le (sq_nonneg s)
  have v : 0 ≤ V := by linarith [sq_nonneg s]
  have w : 0 ≤ H := by linarith [sq_nonneg s]
  have b₁ : 3/4*s^2 ≤ V+H := by linarith [sq_nonneg s]
  linarith only [z,mul_le_mul_of_nonneg_right a₁ v,mul_le_mul_of_nonneg_right (growth m hx l) w,
    mul_le_mul_of_nonneg_left b₁ (sub_nonneg.mpr l),
    mul_le_of_le_one_left (mul_nonneg u.tol.le (pow_nonneg r.le 3)) kappa_le]

end Reuleaux
