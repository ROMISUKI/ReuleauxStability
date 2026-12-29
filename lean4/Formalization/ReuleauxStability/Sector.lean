import Mathlib

/-! §§2–3. Sine interpolation on the fundamental sector. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory

def L : ℝ := π / 3
def S : ℝ := sin L
def a (x : ℝ) := sin (L - x) / S
def b (x : ℝ) := sin x / S
def A (x : ℝ) := a x + b x
def w (x : ℝ) := A x - 1
def G (x s : ℝ) := sin (min x s) * a (max x s)
abbrev sector := Icc 0 L
abbrev innerSector := Ioo 0 L

lemma L_pos : 0 < L := div_pos pi_pos (by norm_num)
lemma L_small : L < 4/3 := by unfold L; linarith [pi_lt_four]
lemma L_half_pi : L ≤ π/2 := by unfold L; linarith [pi_pos]
lemma cos_L : cos L = 1/2 := cos_pi_div_three
lemma S_eq : S = √3/2 := sin_pi_div_three
lemma S_sq : S^2 = 3/4 := by rw [S_eq,div_pow,sq_sqrt (by norm_num)]; norm_num
lemma S_pos : 0 < S := by rw [S_eq]; positivity
lemma S_lower : 3/4 < S := by nlinarith [S_pos,S_sq]
lemma S_upper : S < 1 := by nlinarith [S_sq]
lemma sin_half : sin (L/2) = 1/2 := by rw [show L/2 = π/6 by unfold L; ring, sin_pi_div_six]
lemma cos_half : cos (L/2) = S := by
  rw [show L/2 = π/6 by unfold L; ring, cos_pi_div_six,S_eq]

variable {x s t : ℝ}

lemma flip_mem (h : x ∈ sector) : L-x ∈ sector :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
lemma flip_inner (h : x ∈ innerSector) : L-x ∈ innerSector :=
  ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩
lemma zero_mem : 0 ∈ sector := ⟨le_rfl,L_pos.le⟩
lemma L_mem : L ∈ sector := ⟨L_pos.le,le_rfl⟩
lemma half_mem : L/2 ∈ sector := ⟨by linarith [L_pos], by linarith [L_pos]⟩

@[simp] lemma a_flip (x : ℝ) : a (L-x) = b x := by simp [a,b]
@[simp] lemma b_flip (x : ℝ) : b (L-x) = a x := rfl
@[simp] lemma A_flip (x : ℝ) : A (L-x) = A x := by simp [A,add_comm]
@[simp] lemma w_flip (x : ℝ) : w (L-x) = w x := by simp [w]
@[simp] lemma a_zero : a 0 = 1 := by simp [a,show sin L = S from rfl,S_pos.ne']
@[simp] lemma b_zero : b 0 = 0 := by simp [b]
@[simp] lemma a_L : a L = 0 := by simp [a]
@[simp] lemma b_L : b L = 1 := div_self S_pos.ne'
@[simp] lemma w_zero : w 0 = 0 := by simp [w,A]
@[simp] lemma w_L : w L = 0 := by simp [w,A]
lemma b_half : b (L/2) = 1/(2*S) := by unfold b; rw [sin_half]; ring
lemma a_half : a (L/2) = 1/(2*S) := by
  rw [← b_flip, show L-L/2=L/2 by ring,b_half]
lemma A_half : A (L/2) = 1/S := by rw [A,a_half,b_half]; ring
lemma sin_b (x : ℝ) : sin x = S * b x := (mul_div_cancel₀ _ S_pos.ne').symm
lemma cos_a (x : ℝ) : cos x = a x + b x/2 := by
  unfold a b
  rw [sin_sub,cos_L, show sin L = S from rfl]
  have := S_pos
  field_simp
  ring
lemma A_cos (x : ℝ) : S*A x = cos (x-L/2) := by
  rw [cos_sub, cos_half, sin_half, cos_a, sin_b, A]
  ring
lemma sector_identity (x : ℝ) : a x^2 + a x*b x + b x^2 = 1 := by
  have h := sin_sq_add_cos_sq x
  rw [sin_b,cos_a,mul_pow,S_sq] at h
  linarith
lemma A_identity (x : ℝ) : w x*(1+A x) = a x*b x := by
  unfold w A
  nlinarith only [sector_identity x]

lemma sin_nonneg (h : x ∈ sector) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,L_half_pi,pi_pos])
lemma sin_pos (h : x ∈ innerSector) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,L_half_pi,pi_pos])
lemma sin_mono : MonotoneOn sin sector :=
  fun _ hx _ hy h => sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos])
    (hy.2.trans L_half_pi) h
lemma b_bounds (h : x ∈ sector) : 0 ≤ b x ∧ b x ≤ 1 :=
  ⟨div_nonneg (sin_nonneg h) S_pos.le, (div_le_one S_pos).mpr (sin_mono h L_mem h.2)⟩
lemma a_bounds (h : x ∈ sector) : 0 ≤ a x ∧ a x ≤ 1 := b_bounds (flip_mem h)
lemma a_anti : AntitoneOn a sector := by
  intro x hx y hy h
  exact div_le_div_of_nonneg_right (sin_mono (flip_mem hy) (flip_mem hx)
    (sub_le_sub_left h _)) S_pos.le
lemma A_nonneg (h : x ∈ sector) : 0 ≤ A x := add_nonneg (a_bounds h).1 (b_bounds h).1
lemma w_nonneg (h : x ∈ sector) : 0 ≤ w x := by
  have e := A_identity x
  exact nonneg_of_mul_nonneg_left (e.symm ▸ mul_nonneg (a_bounds h).1 (b_bounds h).1)
    (by linarith [A_nonneg h] : 0 < 1+A x)
lemma w_pos (h : x ∈ innerSector) : 0 < w x := by
  have h₁ : 0 < a x := div_pos (sin_pos (flip_inner h)) S_pos
  have h₂ : 0 < b x := div_pos (sin_pos h) S_pos
  have e : 0 < w x*(1+A x) := (mul_pos h₁ h₂).trans_eq (A_identity x).symm
  exact pos_of_mul_pos_left e (by unfold A; positivity)
lemma A_lower (h : x ∈ sector) : 1 ≤ A x := sub_nonneg.mp (w_nonneg h)
lemma A_upper (x : ℝ) : A x ≤ 1/S := by
  rw [le_div_iff₀ S_pos, mul_comm,A_cos]
  exact cos_le_one _
lemma A_coarse (x : ℝ) : A x ≤ 4/3 := by
  apply (A_upper x).trans
  rw [div_le_iff₀ S_pos]
  linarith [S_lower]

lemma sine_growth {d y : ℝ} (hd : d ∈ sector) (hx : -d ≤ x) (hy : y ≤ d) (h : x ≤ y) :
    cos d * (y-x) ≤ sin y - sin x := by
  apply (convex_Icc (-d) d).mul_sub_le_image_sub_of_le_deriv
    continuous_sin.continuousOn differentiable_sin.differentiableOn _
    x ⟨hx,h.trans hy⟩ y ⟨hx.trans h,hy⟩ h
  intro t ht
  have ec : cos |t| = cos t := by rcases abs_choice t with e|e <;> simp [e]
  rw [Real.deriv_sin, ← ec]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hd.2,L_half_pi,pi_pos])
    (abs_le.mpr (interior_subset ht))

lemma sin_lower (h : x ∈ sector) : x/2 ≤ sin x := by
  have e := sine_growth L_mem (neg_nonpos.mpr L_pos.le) h.2 h.1
  rw [sin_zero,cos_L] at e
  linarith
lemma a_drop (h : x ∈ sector) : x/2 ≤ 1-a x ∧ 1-a x ≤ 2*x := by
  have e := sine_growth L_mem (show -L ≤ L-x by linarith [h.2,L_pos]) le_rfl (flip_mem h).2
  have d := (le_abs_self _).trans (abs_sin_sub_sin_le L (L-x))
  rw [cos_L,sub_sub_cancel,show sin L = S from rfl,sin_b,b_flip] at e
  rw [sub_sub_cancel,abs_of_nonneg h.1,show sin L = S from rfl,sin_b,b_flip] at d
  constructor <;> apply le_of_mul_le_mul_left _ S_pos
  · nlinarith only [e,mul_le_mul_of_nonneg_right S_upper.le h.1]
  · nlinarith only [d,h.1,mul_le_mul_of_nonneg_right S_lower.le h.1]

@[fun_prop] lemma continuous_a : Continuous a := by unfold a; fun_prop
@[fun_prop] lemma continuous_b : Continuous b := by unfold b; fun_prop
@[fun_prop] lemma continuous_A : Continuous A := by unfold A; fun_prop
@[fun_prop] lemma continuous_w : Continuous w := by unfold w; fun_prop
@[fun_prop] lemma continuous_G : Continuous (fun z : ℝ × ℝ => G z.1 z.2) := by
  unfold G; fun_prop
lemma G_left (h : x ≤ s) : G x s = sin x * a s := by simp [G,min_eq_left h,max_eq_right h]
lemma G_right (h : s ≤ x) : G x s = sin s * a x := by simp [G,min_eq_right h,max_eq_left h]
lemma G_comm (x s : ℝ) : G x s = G s x := by simp [G,min_comm x s,max_comm x s]
lemma G_flip (x s : ℝ) : G (L-x) (L-s) = G x s := by
  rcases le_total x s with h|h
  · rw [G_left h,G_right (sub_le_sub_left h _),a_flip,a,b]; ring
  · rw [G_right h,G_left (sub_le_sub_left h _),a_flip,a,b]; ring
lemma G_diag (s : ℝ) : G s s = S*w s*(1+A s) := by
  rw [G_left le_rfl, sin_b, mul_assoc S (w s), A_identity]; ring
lemma G_nonneg (hx : x ∈ sector) (hs : s ∈ sector) : 0 ≤ G x s := by
  rcases le_total x s with h|h
  · rw [G_left h]; exact mul_nonneg (sin_nonneg hx) (a_bounds hs).1
  · rw [G_right h]; exact mul_nonneg (sin_nonneg hs) (a_bounds hx).1
lemma G_major (hx : x ∈ sector) (hs : s ∈ sector) : G x s ≤ sin s * a x := by
  rcases le_total x s with h|h
  · rw [G_left h]
    exact mul_le_mul (sin_mono hx hs h) (a_anti hx hs h) (a_bounds hs).1 (sin_nonneg hs)
  · exact (G_right h).le
lemma G_peak (hx : x ∈ sector) (hs : s ∈ sector) : G x s ≤ G s s := by
  rw [G_left (le_refl s)]
  rcases le_total x s with h|h
  · rw [G_left h]
    exact mul_le_mul_of_nonneg_right (sin_mono hx hs h) (a_bounds hs).1
  · rw [G_right h]
    exact mul_le_mul_of_nonneg_left (a_anti hs hx h) (sin_nonneg hs)
lemma G_bound (hx : x ∈ sector) (hs : s ∈ sector) : G x s ≤ (1+S)*w s := by
  refine (G_peak hx hs).trans ?_
  rw [G_diag,mul_right_comm, mul_add S, mul_one,A_cos]
  exact mul_le_mul_of_nonneg_right (by linarith [cos_le_one (s-L/2)]) (w_nonneg hs)

end Reuleaux
