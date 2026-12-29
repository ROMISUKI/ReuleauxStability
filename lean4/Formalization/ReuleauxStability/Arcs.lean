import Formalization.ReuleauxStability.StripValues

/-! Circular arcs and vertices in terms of the boundary point with
prescribed outward normal. A trace of radius zero is a single vertex. -/
noncomputable section
namespace Reuleaux
open Set Real Metric
open scoped RealInnerProductSpace Topology

def tracePoint (K : Body) (x : ℝ) := contact K (normal x)

def Trace (K : Body) (u v r : ℝ) := ∃ p : ℂ,
  ∀ x ∈ Icc u v, tracePoint K x = p + r • normal x

def ReuleauxPentagon (K : Body) := UnitWidth K ∧
  ∃ a b c d e : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < a+π ∧
    Trace K a b 0 ∧ Trace K b c 1 ∧ Trace K c d 0 ∧ Trace K d e 1 ∧
    Trace K e (a+π) 0

variable {K : Body} {l r t u v : ℝ}

lemma Trace.opposite (h : UnitWidth K) (e : Trace K u v r) :
    Trace K (u+π) (v+π) (1-r) := by
  obtain ⟨p,f⟩ := e
  refine ⟨p,fun x hx => ?_⟩
  have a := f (x-π) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have b := h.antipodal (normal_norm (x-π)) (contact_mem _ _) (contact_mem _ _)
    (supp_contact _ _) (supp_contact _ _)
  change tracePoint K (x-π) - contact K (-normal (x-π)) = _ at b
  rw [a,← normal_pi,sub_add_cancel] at b
  have q : normal (x-π) = -normal x := by
    have m := normal_pi (x-π)
    rw [sub_add_cancel] at m
    rw [m,neg_neg]
  rw [q] at b
  unfold tracePoint
  rw [smul_neg] at b
  rw [sub_smul,one_smul]
  linear_combination -b

lemma Trace.join (a : Trace K u v r) (b : Trace K v t r) (l : u ≤ v) (q : v ≤ t) :
    Trace K u t r := by
  obtain ⟨p,i⟩ := a
  obtain ⟨w,j⟩ := b
  have e : p = w := add_right_cancel ((i _ ⟨l,le_rfl⟩).symm.trans (j _ ⟨le_rfl,q⟩))
  subst w
  refine ⟨p,fun x hx => ?_⟩
  rcases le_total x v with h|h
  · exact i _ ⟨hx.1,h⟩
  · exact j _ ⟨h,hx.2⟩

lemma normal_basis {p q : ℂ} {x : ℝ} (a : ⟪normal x,p⟫ = ⟪normal x,q⟫)
    (b : ⟪normal (x+π/2),p⟫ = ⟪normal (x+π/2),q⟫) : p = q := by
  have e : ∀ y, ⟪normal y,p-q⟫ = 0 := by
    intro y
    have r := normal_resolve x (y-x)
    rw [add_sub_cancel] at r
    rw [r,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      inner_sub_right,inner_sub_right,a,b]
    ring
  by_contra ne
  obtain ⟨h,j⟩ := unit_direction (sub_ne_zero.mpr ne)
  have s := e (‖p-q‖⁻¹ • (p-q)).arg
  rw [normal_arg h,j] at s
  exact ne (sub_eq_zero.mp (norm_eq_zero.mp s))

lemma trace_support (h : UnitWidth K) (lt : u < v) (p : ℂ)
    (e : ∀ x ∈ Icc u v, angular K x = harmonic p x+r) : Trace K u v r := by
  refine ⟨p,fun x hx => normal_basis (x:=x) ?_ ?_⟩
  · rw [tracePoint,← supp_contact,← angular,e _ hx,harmonic,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,normal_norm,one_pow,mul_one]
  · have a := ((sinusoid_deriv p x).add_const r).hasDerivWithinAt (s:=Icc u v)
    have b : HasDerivWithinAt (angular K) ⟪normal (x+π/2),p⟫ (Icc u v) x :=
      a.congr_of_mem e hx
    have y := uniqueDiffOn_Icc lt x hx
    have q := ((h.angular_deriv x).hasDerivWithinAt.derivWithin y).symm.trans (b.derivWithin y)
    rw [inner_add_right,real_inner_smul_right,normal_dot,
      show x-(x+π/2)=-(π/2) by ring,cos_neg,cos_pi_div_two,mul_zero,add_zero]
    exact q

lemma trace_formula (h : UnitWidth K) (z : ℝ) (lt : u < v)
    (e : ∃ a b : ℝ, ∀ x ∈ Icc u v, angular K (z+x) = a*cos x + b*sin x + r) :
    Trace K (z+u) (z+v) r := by
  obtain ⟨a,b,f⟩ := e
  obtain ⟨p,ep⟩ := shifted_project (F:=fun x => a*cos x+b*sin x)
    ⟨⟨a,b⟩,fun x => normal_inner x _⟩ z
  apply trace_support h (by linarith) p
  intro x hx
  have i := f (x-z) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [add_sub_cancel] at i
  have j := ep (x-z)
  rw [sub_add_cancel] at j
  rw [j,i]

theorem trace_frontier (h : UnitWidth K) : range (tracePoint K) = frontier (K : Set ℂ) := by
  rw [frontier,K.isCompact.isClosed.closure_eq]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨contact_mem _ _,fun i => ?_⟩
    obtain ⟨ε,r,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp i)
    have m : tracePoint K x+(ε/2) • normal x ∈ K := by
      apply b
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,normal_norm,mul_one,
        Real.norm_eq_abs,abs_of_pos (half_pos r)]
      linarith
    have a := inner_le_supp m (normal x)
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,normal_norm,
      supp_contact,tracePoint] at a
    linarith
  · rintro ⟨hp,ne⟩
    let F := fun u => supp K u - ⟪u,p⟫
    have c : Continuous F := (continuous_supp K).sub (by fun_prop)
    obtain ⟨u,hu,b⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
      ⟨normal 0,by simp⟩ c.continuousOn
    have n : ‖u‖ = 1 := by simpa using hu
    have le : F u ≤ 0 := by
      by_contra! pos
      apply ne
      apply mem_interior_iff_mem_nhds.mpr
      refine Metric.mem_nhds_iff.mpr ⟨F u,pos,fun q hq => (mem_iff_support K).mpr ?_⟩
      intro z hz
      have m : F u ≤ F z := b (by simpa using hz)
      have v := real_inner_le_norm z (q-p)
      rw [hz,one_mul,inner_sub_right,← dist_eq_norm] at v
      unfold F at m
      linarith [mem_ball.mp hq]
    refine ⟨u.arg,?_⟩
    rw [tracePoint,normal_arg n]
    have a := h.quadratic n hp
    rw [inner_sub_right,← supp_contact] at a
    unfold F at le
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith

end Reuleaux
