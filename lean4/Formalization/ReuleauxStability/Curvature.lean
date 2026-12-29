import Formalization.ReuleauxStability.Regularity

/-! §2. The curvature-radius bounds, obtained at every twice differentiable
normal by comparison with a fixed supporting point and its antipode. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

def radius (K : Body) (x : ℝ) := deriv (deriv (angular K)) x + angular K x
def harmonic (p : ℂ) (x : ℝ) := ⟪normal x,p⟫

lemma harmonic_deriv (p : ℂ) (x : ℝ) :
    deriv (harmonic p) x = harmonic p (x+π/2) := (sinusoid_deriv p x).deriv
lemma harmonic_second (p : ℂ) (x : ℝ) :
    HasDerivAt (deriv (harmonic p)) (-harmonic p x) x := by
  rw [show deriv (harmonic p) = fun t => harmonic p (t+π/2) from funext (harmonic_deriv p)]
  apply HasDerivAt.comp_add_const
  have e := sinusoid_deriv p (x+π/2)
  rw [show x+π/2+π/2=x+π by ring,normal_pi,inner_neg_left] at e
  exact e

lemma harmonic_smooth (p : ℂ) : ContDiff ℝ 2 (harmonic p) := by
  rw [show harmonic p = fun x => p.re*cos x + p.im*sin x from funext (fun x => normal_inner x p)]
  fun_prop

lemma second_nonneg {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) (c : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! neg
  have h' := isLocalMax_of_deriv_deriv_neg neg h.deriv_eq_zero c
  have e : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h,h'] with t a b
    exact le_antisymm b a
  have d := e.deriv.deriv_eq
  simp at d
  exact neg.ne d

variable {K : Body} {x : ℝ}

lemma UnitWidth.smooth (h : UnitWidth K) : ContDiff ℝ 1 (angular K) := by
  rw [contDiff_one_iff_deriv]
  obtain ⟨C,p,b⟩ := h.derivative_lipschitz
  refine ⟨fun t => (h.angular_deriv t).differentiableAt,?_⟩
  apply (show LipschitzWith ⟨C,p.le⟩ (deriv (angular K)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,dist_eq_norm]
  exact b _ _

lemma UnitWidth.derivative_ac (h : UnitWidth K) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (deriv (angular K)) a b := by
  obtain ⟨C,p,d⟩ := h.derivative_lipschitz
  have l : LipschitzWith ⟨C,p.le⟩ (deriv (angular K)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact d _ _
  exact l.lipschitzOnWith.absolutelyContinuousOnInterval

lemma UnitWidth.radius_nonneg (h : UnitWidth K)
    (e : DifferentiableAt ℝ (deriv (angular K)) x) : 0 ≤ radius K x := by
  let p := contact K (normal x)
  let f := fun t => angular K t - harmonic p t
  have a : angular K x = harmonic p x := supp_contact _ _
  have lo : IsLocalMin f x := by
    apply Eventually.of_forall
    intro t
    change f x ≤ f t
    unfold f
    rw [a,sub_self]
    exact sub_nonneg.mpr (inner_le_supp (contact_mem K _) _)
  have ed : deriv f = fun t => deriv (angular K) t - deriv (harmonic p) t := by
    funext t
    exact ((h.angular_deriv t).differentiableAt.hasDerivAt.sub
      (show DifferentiableAt ℝ (harmonic p) t from (sinusoid_deriv p t).differentiableAt).hasDerivAt).deriv
  have c : Continuous f := (continuous_angular K).sub (harmonic_smooth p).continuous
  have le := second_nonneg lo c.continuousAt
  have d := (e.hasDerivAt.fun_sub (harmonic_second p x)).deriv
  rw [ed,d,sub_neg_eq_add,← a] at le
  exact le

lemma UnitWidth.radius_pi (h : UnitWidth K) (x : ℝ) : radius K (x+π) = 1-radius K x := by
  have f : (fun t => angular K (t+π)) = (fun t => 1-angular K t) := funext h.angular_pi
  have g : (fun t => deriv (angular K) (t+π)) = (fun t => -deriv (angular K) t) := by
    funext t
    rw [← deriv_comp_add_const,f,deriv_const_sub]
  have e : deriv (deriv (angular K)) (x+π) = -deriv (deriv (angular K)) x := by
    rw [← deriv_comp_add_const,g,deriv.fun_neg]
  rw [radius,radius,h.angular_pi,e]
  ring

theorem UnitWidth.radius_bounds (h : UnitWidth K) :
    ∀ᵐ x : ℝ, radius K x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨C,p,d⟩ := h.derivative_lipschitz
  have l : LipschitzWith ⟨C,p.le⟩ (deriv (angular K)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact d _ _
  have r := l.comp ((LipschitzWith.id (α:=ℝ)).add (LipschitzWith.const π))
  filter_upwards [l.ae_differentiableAt_real,r.ae_differentiableAt_real] with x hx hy
  have z : DifferentiableAt ℝ (deriv (angular K)) (x+π) := by
    rw [← differentiableAt_comp_add_const]
    exact hy
  have u := h.radius_nonneg z
  rw [h.radius_pi] at u
  exact ⟨h.radius_nonneg hx,by linarith⟩

end Reuleaux
