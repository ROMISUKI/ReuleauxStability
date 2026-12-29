import Formalization.ReuleauxStability.Levels
import Formalization.ReuleauxStability.Upper

/-! §7. A threefold body may have any centre. The definition uses
invariance of the set, and all Euclidean isometries remain admissible
when minimizing the distance. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def Threefold (K : Body) := ∃ p : ℂ,
  rotateBody (moved K (place 0 (-p))) (2*L) = moved K (place 0 (-p))

variable {K : Body}

lemma angular_ext {T : Body} (e : ∀ x, angular K x = angular T x) : K = T := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  rw [hausdorff_angular _ _ le_rfl]
  intro x
  rw [e,sub_self,abs_zero]

lemma threefold_iff : Threefold K ↔
    ∃ p : ℂ, Function.Periodic (fun x => angular K x - harmonic p x) (2*L) := by
  unfold Threefold
  apply exists_congr
  intro p
  have u : ∀ x, angular (moved K (place 0 (-p))) x = angular K x - harmonic p x := by
    intro x
    rw [place_support,add_zero,inner_neg_right,harmonic,sub_eq_add_neg]
  constructor
  · intro e x
    have a := congrArg (fun U => angular U x) e
    simpa only [angular_rotate,u] using a
  · intro e
    apply angular_ext
    intro x
    rw [angular_rotate,u,u]
    exact e x

lemma threefold_of_period (p : Function.Periodic (angular K) (2*L)) : Threefold K :=
  threefold_iff.mpr ⟨0,by simpa [harmonic] using p⟩

lemma normal_period : Function.Periodic normal (2*π) := by
  intro t
  rw [two_mul,← add_assoc,normal_pi,normal_pi,neg_neg]

lemma normal_resolve (x y : ℝ) :
    normal (x+y) = cos y • normal x + sin y • normal (x+π/2) := by
  apply Complex.ext
  · simp [cos_add,-Complex.ofReal_cos,-Complex.ofReal_sin]; ring
  · simp [sin_add,-Complex.ofReal_cos,-Complex.ofReal_sin]; ring

lemma mapped_angles (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ α : ℝ, (∀ t, A (normal t) = normal (α+t)) ∨
      (∀ t, A (normal t) = normal (α-t)) := by
  let α := (A (normal 0)).arg
  let β := (A (normal (π/2))).arg
  have ea : A (normal 0) = normal α := (normal_arg (by simp)).symm
  have eb : A (normal (π/2)) = normal β := (normal_arg (by simp)).symm
  have q := A.inner_map_map (normal 0) (normal (π/2))
  rw [ea,eb,normal_dot,normal_dot,sub_zero,cos_pi_div_two,← cos_pi_div_two] at q
  have sum : ∀ t, A (normal t) = cos t • normal α + sin t • normal β := by
    intro t
    have r := normal_resolve 0 t
    rw [zero_add,zero_add] at r
    rw [r,map_add,map_smul,map_smul,ea,eb]
  refine ⟨α,?_⟩
  obtain ⟨n,e|e⟩ := cos_eq_cos_iff.mp q.symm
  · left
    intro t
    rw [sum,normal_resolve α t,show β=α+π/2+n*(2*π) by linarith,
      normal_period.int_mul n]
  · right
    intro t
    rw [sum,sub_eq_add_neg,normal_resolve α (-t),cos_neg,sin_neg,
      show β=α-π/2+n*(2*π) by linarith,normal_period.int_mul n,
      show α+π/2=α-π/2+π by ring,normal_pi,neg_smul,smul_neg,neg_neg]

lemma Threefold.move (h : Threefold K) (g : Motion) : Threefold (moved K g) := by
  obtain ⟨p,e⟩ := threefold_iff.mp h
  let A := g.toRealLinearIsometryEquiv
  let F := fun t => angular K t - harmonic p t
  refine threefold_iff.mpr ⟨g p,?_⟩
  have d : ∀ t, angular (moved K g) t - harmonic (g p) t =
      supp K (A.symm (normal t)) - ⟪A.symm (normal t),p⟫ := by
    intro t
    have a := A.inner_map_map (A.symm (normal t)) p
    rw [A.apply_symm_apply] at a
    change ⟪normal t,g.toRealLinearIsometryEquiv p⟫ = _ at a
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,inner_sub_right] at a
    rw [angular,moved_supp,harmonic,← a]
    unfold A
    ring
  intro x
  dsimp only
  rw [d,d]
  obtain ⟨α,q|q⟩ := mapped_angles A.symm
  · rw [q,q,← add_assoc]
    exact e (α+x)
  · rw [q,q,← sub_sub]
    exact e.sub_eq (α-x)

lemma Threefold.period (h : UnitWidth K) (n : Nodes K) (k : Threefold K) :
    Function.Periodic (angular K) (2*L) := by
  obtain ⟨p,e⟩ := threefold_iff.mp k
  have u := e 0
  have v := e L
  dsimp only at u v
  rw [zero_add,n.1,n.2.2,harmonic,twoL,inner_sub_left,← normal_zero,
    ← harmonic,← harmonic] at u
  rw [show L+2*L=0+π by unfold L; ring,h.angular_pi,n.1,n.2.1,harmonic,normal_pi,
    inner_neg_left,← harmonic] at v
  have p0 : harmonic p 0 = 0 := by linarith
  have pL : harmonic p L = 0 := by linarith
  have z : ∀ x, harmonic p x = 0 := by
    intro x
    unfold harmonic
    rw [normal_sector x,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ← normal_zero,← harmonic,← harmonic,p0,pL]
    ring
  simpa only [z,sub_zero] using e

lemma threefold_equal (h : UnitWidth K) (n : Nodes K) (k : Threefold K) :
    f₁ K = f₀ K ∧ f₂ K = f₀ K := by
  have p := Threefold.period h n k
  constructor
  · funext x
    have a := h.angular_pi x
    rw [show x+π=x+L+2*L by unfold L; ring,p (x+L)] at a
    rw [f₁,f₀,add_comm L x,a,H_shift]
    ring
  · funext x
    rw [f₂,f₀,add_comm (2*L) x,p x,H_period x]

theorem threefold_dist (h : UnitWidth K) (n : Nodes K) (k : Threefold K) :
    dist K triangle ≤ (1+S)*sectorMass K/3 := by
  obtain ⟨a,b,c,_,i,j,l⟩ := green_representation h n
  obtain ⟨e,f⟩ := threefold_equal h n k
  rw [e] at j
  rw [f] at l
  have q : ∀ x ∈ sector, |f₀ K x| ≤ (1+S)*sectorMass K/3 := by
    intro x hx
    have u := v_bound a hx
    have t := v_bound b hx
    have z := v_bound c hx
    have nn := v_nonneg a hx
    rw [i hx] at u nn
    rw [j hx] at t
    rw [l hx] at z
    rw [abs_of_nonneg nn]
    unfold sectorMass M
    linarith
  apply three_dist h triangle_width ((abs_nonneg _).trans (q 0 zero_mem)) q
  · intro x hx
    have r := q x hx
    rwa [← e,f₁,abs_neg] at r
  · intro x hx
    have r := q x hx
    rwa [← f,f₂] at r

def symSlope : ℝ := 3/(1+S)

theorem threefold_lower (h : UnitWidth K) (k : Threefold K) (hd : 0 < d K)
    (small : d K ≤ L/48) :
    symSlope - (28*√(245*π)^3)*√(d K) ≤ excess K/d K := by
  obtain ⟨g,_,_,_,_,n,u,_⟩ := small_matching K small
  have inv : d (moved K g) = d K := orbit_invariant K triangle g
  have b := (d_le_dist _).trans (threefold_dist (h.move g) n (k.move g))
  rw [inv] at b
  have r : symSlope*d K ≤ sectorMass (moved K g) := by
    rw [symSlope,div_mul_eq_mul_div,div_le_iff₀ (by linarith [S_pos])]
    linarith
  have q := (matched_comparison (h.move g) n (by rwa [inv])).2.2
  rw [inv,pow_succ (√(d K)) 2,sq_sqrt hd.le] at q
  have e := (matched_slope (h.move g) n).2.1
  rw [moved_excess] at e
  rw [le_div_iff₀ hd]
  linarith

theorem threefold_liminf (K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
    (k : ∀ i, Threefold (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    3/(1+S) ≤ liminf (fun i => excess (K i)/d (K i)) atTop := by
  let R := fun i => excess (K i)/d (K i)
  have ub : IsBoundedUnder (· ≤ ·) atTop R :=
    ⟨3,eventually_map.mpr (Eventually.of_forall fun i =>
      (div_le_iff₀ (p i)).mpr (global_upper (h i)))⟩
  have lb : IsBoundedUnder (· ≥ ·) atTop R :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun i =>
      div_nonneg (blaschke_lebesgue (h i)).1 (p i).le)⟩
  have lim : Tendsto (fun i => symSlope - (28*√(245*π)^3)*√(d (K i))) atTop (𝓝 symSlope) := by
    simpa using (tendsto_const_nhds (x:=symSlope)).sub
      ((tendsto_const_nhds (x:=28*√(245*π)^3)).mul t.sqrt)
  apply (le_liminf_iff ub.isCoboundedUnder_ge lb).mpr
  intro a ha
  filter_upwards [lim.eventually (Ioi_mem_nhds ha),
    t.eventually (Iio_mem_nhds (show 0 < L/48 from div_pos L_pos (by norm_num)))] with i hi hs
  exact lt_of_lt_of_le hi (threefold_lower (h i) (k i) (p i) (le_of_lt hs))

end Reuleaux
