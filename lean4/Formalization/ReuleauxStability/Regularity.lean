import Formalization.ReuleauxStability.Support

/-! The contact map of a unit-width convex body is 1-Lipschitz on unit
normals. A quadratic bound for the supporting-plane error gives C¹,¹
angular support without assuming a smooth boundary. -/
noncomputable section
namespace Reuleaux
open Real Set Metric Filter
open scoped RealInnerProductSpace Topology

def normal (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)
def angular (K : Body) (θ : ℝ) := supp K (normal θ)
def contact (K : Body) (u : ℂ) := (supp_attained K u).choose

@[simp] lemma normal_norm (θ : ℝ) : ‖normal θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
@[simp] lemma normal_re (θ : ℝ) : (normal θ).re = cos θ := by
  simp [normal,Complex.exp_mul_I,← Complex.ofReal_cos]
@[simp] lemma normal_im (θ : ℝ) : (normal θ).im = sin θ := by
  simp [normal,Complex.exp_mul_I,← Complex.ofReal_sin]
@[simp] lemma normal_zero : normal 0 = 1 := by simp [normal]
lemma normal_add (x y : ℝ) : normal (x+y) = normal x * normal y := by
  simp [normal,add_mul,Complex.exp_add]
lemma normal_pi (θ : ℝ) : normal (θ+π) = -normal θ := by
  rw [normal_add,show normal π = -1 from Complex.exp_pi_mul_I,mul_neg_one]
lemma normal_arg {u : ℂ} (h : ‖u‖ = 1) : normal u.arg = u := by
  simpa [h,normal] using Complex.norm_mul_exp_arg_mul_I u
lemma normal_inner (θ : ℝ) (z : ℂ) : ⟪normal θ,z⟫ = z.re*cos θ + z.im*sin θ := by
  rw [Complex.inner]
  simp
lemma normal_dot (θ φ : ℝ) : ⟪normal θ,normal φ⟫ = cos (φ-θ) := by
  rw [normal_inner,normal_re,normal_im,cos_sub]
lemma normal_chord (x y : ℝ) : ‖normal x - normal y‖ ≤ ‖x-y‖ := by
  have id : normal x - normal y = (normal (x-y)-1)*normal y := by
    rw [sub_mul, ← normal_add,sub_add_cancel,one_mul]
  rw [id,norm_mul,normal_norm,mul_one]
  unfold normal
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
@[fun_prop] lemma continuous_normal : Continuous normal := by unfold normal; fun_prop
@[fun_prop] lemma continuous_angular (K : Body) : Continuous (angular K) :=
  (continuous_supp K).comp continuous_normal

variable {K : Body} {u z : ℂ}

lemma UnitWidth.angular_pi (h : UnitWidth K) (θ : ℝ) : angular K (θ+π) = 1-angular K θ := by
  rw [angular,normal_pi,angular]
  linarith [h _ (normal_norm θ)]

lemma contact_mem (K : Body) (u : ℂ) : contact K u ∈ K :=
  (supp_attained K u).choose_spec.1
lemma supp_contact (K : Body) (u : ℂ) : supp K u = ⟪u,contact K u⟫ :=
  (supp_attained K u).choose_spec.2.1
lemma UnitWidth.contact_sub (h : UnitWidth K) (hu : ‖u‖ = 1) :
    contact K u - u ∈ K := by
  have a := h.antipodal hu (contact_mem _ _) (contact_mem _ _)
    (supp_contact _ _) (supp_contact _ _)
  rw [show contact K u - u = contact K (-u) by linear_combination a]
  exact contact_mem _ _

lemma UnitWidth.quadratic (h : UnitWidth K) (hu : ‖u‖ = 1) (hz : z ∈ K) :
    ‖contact K u - z‖ ^ 2 ≤ 2 * ⟪u, contact K u - z⟫ := by
  have d := h.diameter (h.contact_sub hu) hz
  rw [dist_eq_norm,sub_right_comm] at d
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_sub_sq_real,hu,real_inner_comm] at e
  linarith

lemma UnitWidth.contact_lipschitz (h : UnitWidth K) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖contact K u - contact K z‖ ≤ ‖u-z‖ := by
  have a := h.quadratic hu (contact_mem K z)
  have b := h.quadratic hz (contact_mem K u)
  rw [norm_sub_rev, ← neg_sub (contact K u), inner_neg_right] at b
  have d := real_inner_le_norm (u-z) (contact K u-contact K z)
  rw [inner_sub_left] at d
  by_contra! lt
  nlinarith only [a,b,d,mul_lt_mul_of_pos_right lt ((norm_nonneg _).trans_lt lt)]

lemma UnitWidth.support_remainder (h : UnitWidth K) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    |supp K z - supp K u - ⟪z-u,contact K u⟫| ≤ ‖z-u‖^2 := by
  have a := inner_le_supp (contact_mem K u) z
  have b := inner_le_supp (contact_mem K z) u
  have d := real_inner_le_norm (z-u) (contact K z-contact K u)
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at d
  rw [inner_sub_left,abs_le]
  have e := mul_le_mul_of_nonneg_left (h.contact_lipschitz hz hu) (norm_nonneg (z-u))
  constructor <;> nlinarith only [a,b,d,e,supp_contact K z,supp_contact K u,sq_nonneg ‖z-u‖]

def tangentSupport (K : Body) (θ : ℝ) :=
  ⟪normal (θ+π/2),contact K (normal θ)⟫

lemma sinusoid_deriv (z : ℂ) (θ : ℝ) :
    HasDerivAt (fun x => ⟪normal x,z⟫) ⟪normal (θ+π/2),z⟫ θ := by
  simp only [normal_inner,cos_add_pi_div_two,sin_add_pi_div_two]
  exact ((hasDerivAt_cos θ).const_mul z.re).add ((hasDerivAt_sin θ).const_mul z.im)

theorem UnitWidth.angular_deriv (h : UnitWidth K) (θ : ℝ) :
    HasDerivAt (angular K) (tangentSupport K θ) θ := by
  let p := contact K (normal θ)
  let f := fun x : ℝ => angular K x - ⟪normal x,p⟫
  have df : HasDerivAt f 0 θ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds θ hc] with x hx
    have e := h.support_remainder (normal_norm θ) (normal_norm x)
    rw [inner_sub_left] at e
    have e' : |f x - f θ| ≤ ‖normal x-normal θ‖^2 := by
      unfold f angular p
      rw [show ∀ a b c d : ℝ, a-b-(c-d)=a-c-(b-d) by intros; ring]
      exact e
    rw [smul_zero,sub_zero,Real.norm_eq_abs]
    rw [mem_ball,dist_eq_norm] at hx
    exact e'.trans ((pow_le_pow_left₀ (norm_nonneg _) (normal_chord x θ) 2).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)))
  have eq : f + (fun x => ⟪normal x,p⟫) = angular K := by
    funext x; simp [f]
  have d := df.add (sinusoid_deriv p θ)
  rw [eq,zero_add] at d
  exact d

theorem UnitWidth.derivative_lipschitz (h : UnitWidth K) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ φ, |deriv (angular K) θ - deriv (angular K) φ| ≤ C * ‖θ-φ‖ := by
  obtain ⟨C,hc,b⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨C+1, by linarith,fun θ φ => ?_⟩
  rw [(h.angular_deriv θ).deriv,(h.angular_deriv φ).deriv,tangentSupport,tangentSupport]
  let u := normal (θ+π/2)
  let z := normal (φ+π/2)
  let p := contact K (normal θ)
  let q := contact K (normal φ)
  have d₁ : ‖u-z‖ ≤ ‖θ-φ‖ := by simpa [u,z] using normal_chord (θ+π/2) (φ+π/2)
  have d₂ : ‖p-q‖ ≤ ‖θ-φ‖ :=
    (h.contact_lipschitz (normal_norm θ) (normal_norm φ)).trans (normal_chord θ φ)
  have a := (abs_real_inner_le_norm (u-z) p).trans
    (mul_le_mul d₁ (b _ (contact_mem K _)) (norm_nonneg _) (norm_nonneg _))
  have e := abs_real_inner_le_norm z (p-q)
  rw [inner_sub_left] at a
  rw [inner_sub_right,show ‖z‖ = 1 from normal_norm _,one_mul] at e
  exact (abs_sub_le ⟪u,p⟫ ⟪z,p⟫ ⟪z,q⟫).trans
    ((add_le_add a (e.trans d₂)).trans_eq (by ring))

end Reuleaux
