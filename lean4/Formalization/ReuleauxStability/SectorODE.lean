import Formalization.ReuleauxStability.Linearization
import Formalization.ReuleauxStability.Curvature

/-! The last assertion of Lemma 2.1. We use the three open sectors in
a fundamental half-turn and their translates by antiperiodicity. No
derivative across a switching angle is required. -/
noncomputable section
namespace Reuleaux
open Real Set Filter
open scoped Topology RealInnerProductSpace

def Oscillator (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ innerSector, DifferentiableAt ℝ f x ∧ HasDerivAt (deriv f) (-f x) x

def PiecewiseSolution (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f (x+π) = -f x) ∧
    ∀ z : ℝ, z = 0 ∨ z = L ∨ z = 2*L → Oscillator (fun x => f (z+x))

lemma constant_on_sector {f : ℝ → ℝ} (e : ∀ x ∈ innerSector, HasDerivAt f 0 x) :
    ∃ a, ∀ x ∈ innerSector, f x = a :=
  isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun x hx => (e x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (e x hx).deriv)

lemma oscillator_interp {f : ℝ → ℝ} (c : Continuous f) (h : Oscillator f) :
    ∀ x ∈ sector, f x = a x*f 0 + b x*f L := by
  obtain ⟨u,hu⟩ := constant_on_sector
    (f:=fun x => f x*cos x - deriv f x*sin x) (by
      intro x hx
      obtain ⟨i,j⟩ := h x hx
      convert (i.hasDerivAt.mul (hasDerivAt_cos x)).sub (j.mul (hasDerivAt_sin x)) using 1
      ring)
  obtain ⟨v,hv⟩ := constant_on_sector
    (f:=fun x => f x*sin x + deriv f x*cos x) (by
      intro x hx
      obtain ⟨i,j⟩ := h x hx
      convert (i.hasDerivAt.mul (hasDerivAt_sin x)).add (j.mul (hasDerivAt_cos x)) using 1
      ring)
  have e : EqOn f (fun x => u*cos x+v*sin x) innerSector := by
    intro x hx
    dsimp
    rw [← hu x hx,← hv x hx]
    linarith only [congrArg (fun t => f x*t) (sin_sq_add_cos_sq x)]
  have w := e.closure c (by fun_prop)
  rw [innerSector,closure_Ioo L_pos.ne] at w
  intro x hx
  simp only [w hx,w zero_mem,w L_mem,cos_zero,sin_zero,cos_L,show sin L = S from rfl,cos_a x,sin_b x]
  ring

lemma oscillator_of_interp {f : ℝ → ℝ}
    (e : ∀ x ∈ sector, f x = a x*f 0 + b x*f L) : Oscillator f := by
  let p := translator (f 0) (f L)
  intro x hx
  have a₁ : f =ᶠ[𝓝 x] harmonic p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [e t (Ioo_subset_Icc_self ht),harmonic,← zero_add t,normal_interp,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,zero_add,zero_add]
    unfold p
    rw [translator_zero,translator_L]
  refine ⟨(sinusoid_deriv p x).differentiableAt.congr_of_eventuallyEq a₁,?_⟩
  rw [a₁.eq_of_nhds]
  exact (harmonic_second p x).congr_of_eventuallyEq a₁.deriv

theorem tangent_iff (f : ℝ → ℝ) :
    (∃ φ p, f = tangent φ p) ↔ PiecewiseSolution f := by
  constructor
  · rintro ⟨φ,p,rfl⟩
    have c : Continuous (deriv H) := (contDiff_one_iff_deriv.mp triangle_width.smooth).2
    refine ⟨(harmonic_smooth p).continuous.add (continuous_const.mul c),tangent_pi φ p,?_⟩
    intro z hz
    apply oscillator_of_interp
    intro x hx
    rw [add_zero]
    exact tangent_interp φ p hx hz
  rintro ⟨c,h,e⟩
  obtain ⟨φ,p,u,v,w,_⟩ := nodal_parameters (f 0) (-f L) (f (2*L))
  replace v := neg_injective v
  have j : ∀ z : ℝ, z = 0 ∨ z = L ∨ z = 2*L → ∀ x ∈ sector, f (z+x) = tangent φ p (z+x) := by
    intro z hz x hx
    have t := oscillator_interp (f:=fun x => f (z+x)) (by fun_prop) (e z hz) x hx
    rw [t,add_zero,tangent_interp φ p hx hz]
    rcases hz with rfl|rfl|rfl
    · rw [zero_add,u,v]
    · rw [← two_mul L,v,w]
    · rw [show 2*L+L=0+π by unfold L; ring,h,tangent_pi,u,w]
  have a : Function.Periodic (fun x => |f x - tangent φ p x|) π := by
    intro x
    simp only [h,tangent_pi,neg_sub_neg,abs_sub_comm]
  refine ⟨φ,p,funext fun x => ?_⟩
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x 0
  rw [zero_add] at hm
  have i : ∀ t ∈ Ico 0 π, f t = tangent φ p t := by
    intro t ht
    rcases le_total t L with l|l
    · simpa using j 0 (.inl rfl) t ⟨ht.1,l⟩
    rcases le_total t (2*L) with r|r
    · simpa using j L (.inr (.inl rfl)) (t-L) ⟨by linarith,by linarith⟩
    · simpa using j (2*L) (.inr (.inr rfl)) (t-2*L)
        ⟨by linarith,by linarith [ht.2,show π = 3*L by unfold L; ring]⟩
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact (a.sub_zsmul_eq m).symm.trans (abs_eq_zero.mpr (sub_eq_zero.mpr (i _ hm)))

theorem lemma_2_1_space (f : ℝ → ℝ) :
    PiecewiseSolution f ↔
      ∃ u v φ : ℝ, ∀ x, f x = u*cos x + v*sin x + φ*deriv H x := by
  rw [← tangent_iff]
  constructor
  · rintro ⟨φ,p,rfl⟩
    exact ⟨p.re,p.im,φ,fun x => by rw [tangent,normal_inner]⟩
  · rintro ⟨u,v,φ,h⟩
    exact ⟨φ,⟨u,v⟩,funext fun x => by rw [h,tangent,normal_inner]⟩

end Reuleaux
