import Formalization.ReuleauxStability.Insertion

/-! The realization statement of Theorem 3.1. The three chart costs
evaluate shorter angular distance at p, L+p and 2L+p modulo π. -/
noncomputable section
namespace Reuleaux
open Real Set Filter
open scoped Topology RealInnerProductSpace

variable {K : Body} {p r u t : ℝ}

lemma Trace.rotate (w : UnitWidth K) (e : Trace K u t r) (l : u < t) (z : ℝ) :
    Trace (rotateBody K z) (u-z) (t-z) r := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,q⟩ := shifted_project (F:=harmonic a) ⟨a,fun _ => rfl⟩ (-z)
  apply trace_support (w.rotate z) (by linarith) b
  intro x hx
  have i := h (x+z) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j := q (x+z)
  rw [add_neg_cancel_right] at j
  rw [angular_rotate,j,angular,supp_contact,← tracePoint,i,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,normal_norm,one_pow,mul_one,harmonic]

lemma ReuleauxPentagon.rotate (e : ReuleauxPentagon K) (z : ℝ) :
    ReuleauxPentagon (rotateBody K z) := by
  obtain ⟨w,a,b,c,d,e,i,j,k,l,m,f,g,h,r,s⟩ := e
  refine ⟨w.rotate z,a-z,b-z,c-z,d-z,e-z,by linarith,by linarith,by linarith,
    by linarith,by linarith,f.rotate w i z,g.rotate w j z,h.rotate w k z,r.rotate w l z,?_⟩
  rw [show a-z+π=a+π-z by ring]
  exact s.rotate w m z

lemma cycle_measures (K : Body) :
    μ₀ (arc₂ K) = μ₂ K ∧ μ₁ (arc₂ K) = μ₀ K ∧ μ₂ (arc₂ K) = μ₁ K := by
  have a : arc₁ (arc₂ K) = K := by
    apply angular_ext
    intro x
    rw [arc₁,arc₂,angular_rotate,angular_rotate,
      show x+(L+π)+2*L=x+2*π by unfold L; ring,angular,normal_period]
    rfl
  have b : arc₂ (arc₂ K) = arc₁ K := by
    apply angular_ext
    intro x
    rw [arc₂,arc₂,arc₁,angular_rotate,angular_rotate,angular_rotate,
      show x+2*L+2*L=x+(L+π) by unfold L; ring]
  exact ⟨rfl,congrArg defectMeasure a,congrArg defectMeasure b⟩

lemma cycle_nodes (h : UnitWidth K) (n : Nodes K) : Nodes (arc₂ K) := by
  unfold Nodes
  rw [arc_two,arc_two,arc_two,add_zero,show 2*L+L=0+π by unfold L; ring,
    show 2*L+2*L=L+π by unfold L; ring,h.angular_pi,h.angular_pi,n.1,n.2.1,n.2.2]
  norm_num

lemma cycle_mass (K : Body) : sectorMass (arc₂ K) = sectorMass K := by
  obtain ⟨a,b,c⟩ := cycle_measures K
  rw [sectorMass,a,b,c,sectorMass,M,M]
  ring

def atFirst (p : ℝ) (K : Body) := cost (μ₀ K) (μ₁ K) (μ₂ K) p
def atSecond (p : ℝ) (K : Body) := cost (μ₁ K) (μ₂ K) (μ₀ K) p
def atThird (p : ℝ) (K : Body) := cost (μ₂ K) (μ₀ K) (μ₁ K) p

def RealizablePoint (c : Body → ℝ) :=
  ∃ K : ℕ → Body, (∀ i, ReuleauxPentagon (K i) ∧ Nodes (K i) ∧ 0 < d (K i)) ∧
    Tendsto (fun i => dist (K i) triangle) atTop (𝓝 0) ∧
    Tendsto (fun i => d (K i)) atTop (𝓝 0) ∧
    Tendsto (fun i => c (K i)/(S*sectorMass (K i))) atTop (𝓝 0) ∧
    Tendsto (fun i => excess (K i)/d (K i)) atTop (𝓝 (2/√3))

lemma RealizablePoint.cycle {f g : Body → ℝ} (h : RealizablePoint f)
    (e : ∀ K, g (arc₂ K) = f K) : RealizablePoint g := by
  obtain ⟨K,w,u,v,b,m⟩ := h
  have eq : arc₂ triangle = triangle := angular_ext fun x => (angular_rotate triangle _ x).trans (H_period x)
  have de : ∀ K, d (arc₂ K) = d K := fun K => orbit_invariant K triangle _
  have di : ∀ K, dist (arc₂ K) triangle = dist K triangle := fun K =>
    calc
      _ = dist (arc₂ K) (arc₂ triangle) := by rw [eq]
      _ = _ := moved_dist K triangle _
  have ex : ∀ K, excess (arc₂ K) = excess K := fun K => moved_excess K _
  refine ⟨fun i => arc₂ (K i),fun i => ⟨(w i).1.rotate _,cycle_nodes (w i).1.1 (w i).2.1,
    (w i).2.2.trans_eq (de _).symm⟩,?_,?_,?_,?_⟩
  · simpa only [di] using u
  · simpa only [de] using v
  · simpa only [e,cycle_mass] using b
  · simpa only [de,ex] using m

lemma positive_small (w : UnitWidth K) (n : Nodes K)
    (p : 0 < sectorMass K) (b : sectorMass K < (1/28)^2) : 0 < d K := by
  have l : √(sectorMass K) < 1/28 := (sqrt_lt (sectorMass_nonneg w) (by norm_num)).mpr b
  obtain ⟨_,e,_,q⟩ := matched_slope w n
  rw [pow_succ _ 2,sq_sqrt p.le] at q
  have a : 0 < excess K := by linarith [mul_lt_mul_of_pos_left l p]
  exact pos_of_mul_pos_right (a.trans_le (excess_upper w)) (by positivity)

theorem first_sector_realization (hp : p ∈ sector) : RealizablePoint (atFirst p) := by
  let δ := fun i : ℕ => min ((1/28:ℝ)^2) (1/((i:ℝ)+1))
  have b : Tendsto δ atTop (𝓝 0) := by
    have e : Tendsto δ atTop (𝓝 (min ((1/28:ℝ)^2) 0)) :=
      (tendsto_const_nhds (x:=((1/28:ℝ)^2))).min tendsto_one_div_add_atTop_nhds_zero_nat
    rw [min_eq_right (by norm_num : (0:ℝ) ≤ (1/28)^2)] at e
    exact e
  have q : ∀ i, 0 < δ i := fun _ => lt_min (by positivity) (by positivity)
  choose K H using fun i => close_sector hp (q i)
  have w := fun i => (H i).1.1
  have n := fun i => (H i).2.1
  have r := fun i => (H i).2.2.1
  have m : Tendsto (fun i => sectorMass (K i)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze b (fun i => (r i).le) fun i => (H i).2.2.2.1.le
  have d₀ : Tendsto (fun i => dist (K i) triangle) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x:=1+S)).mul m
    rw [mul_zero] at t
    exact tendsto_const_nhds.squeeze t (fun _ => dist_nonneg) (fun i => matched_dist_bound (w i) (n i))
  have de : Tendsto (fun i => d (K i)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze d₀ (fun i => d_nonneg _) (fun _ => d_le_dist _)
  have le : ∀ i, dispersion (K i) ∈ Icc 0 (atFirst p (K i)/(S*sectorMass (K i))) := by
    intro i
    obtain ⟨u,v,t,_⟩ := green_representation (w i) (n i)
    obtain ⟨_,_,_,c⟩ := chart_min u v t
    rw [dispersion,spread,total_eq]
    have l := (mul_pos S_pos (r i)).le
    exact ⟨div_nonneg (least_nn u v t) l,div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (c _ hp)) l⟩
  have a : Tendsto (fun i => atFirst p (K i)/(S*sectorMass (K i))) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze b (fun i => (le i).1.trans (le i).2)
      fun i => (div_le_iff₀ (mul_pos S_pos (r i))).mpr
        ((chart_cost_le (w i) hp).trans (H i).2.2.2.2.le)
  refine ⟨K,fun i => ⟨(H i).1,n i,positive_small (w i) (n i) (r i)
    ((H i).2.2.2.1.trans_le (min_le_left ..))⟩,d₀,de,a,?_⟩
  exact (matched_extremizers (Eventually.of_forall fun i => ⟨w i,n i,r i⟩) m).mpr
    (tendsto_const_nhds.squeeze a (fun i => (le i).1) (fun i => (le i).2))

theorem all_directions (hp : p ∈ sector) :
    RealizablePoint (atFirst p) ∧ RealizablePoint (atSecond p) ∧ RealizablePoint (atThird p) := by
  have a := first_sector_realization hp
  have b : RealizablePoint (atSecond p) := by
    apply a.cycle
    intro K
    obtain ⟨i,j,k⟩ := cycle_measures K
    rw [atSecond,i,j,k,atFirst]
  refine ⟨a,b,b.cycle ?_⟩
  intro K
  obtain ⟨i,j,k⟩ := cycle_measures K
  rw [atThird,i,j,k,atSecond]

end Reuleaux
