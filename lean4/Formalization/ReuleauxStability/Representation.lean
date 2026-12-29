import Formalization.ReuleauxStability.Linearization
import Formalization.ReuleauxStability.Boundary

/-! §2. Every matched width-one body gives three capped, joined measures
whose Green potentials are exactly its signed support discrepancies. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set

variable {K : Body} {x : ℝ}

lemma H_weight (hx : x ∈ sector) : H x = 1 - A x/2 := by
  rw [(H_sector hx).1,← A_cos,S_eq]
  have : 0 < √3 := by positivity
  field_simp

lemma green_sector (h : UnitWidth K) (h₀ : angular K 0 = 1/2) (hL : angular K L = 1/2)
    (hx : x ∈ sector) : v (defectMeasure K) x = angular K x - H x := by
  have := cap_finite h.defect_cap
  have co : Continuous (G x) := by unfold G; fun_prop
  have l : EqOn (G x) (fun s => sin s*a x) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact fun _ hs => G_right hs.2
  have r : EqOn (G x) (fun s => sin (L-s)*b x) (uIcc x L) := by
    rw [uIcc_of_le hx.2]
    intro s hs
    rw [G_left hs.1,a,b]
    ring
  rw [v,defect_full h,← intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable 0 x) (co.intervalIntegrable x L),intervalIntegral.integral_congr l,
    intervalIntegral.integral_congr r,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,defect_left h h₀ hx,defect_right h hL hx,H_weight hx]
  rw [cos_a x,cos_a (L-x),sin_b x,sin_b (L-x),a_flip,b_flip,A]
  linear_combination (angular K x-1) * sector_identity x

def rotateBody (K : Body) (t : ℝ) := moved K (place t 0)
lemma UnitWidth.rotate {K : Body} (h : UnitWidth K) (t : ℝ) : UnitWidth (rotateBody K t) :=
  h.move _
lemma angular_rotate (K : Body) (t x : ℝ) : angular (rotateBody K t) x = angular K (x+t) := by
  rw [rotateBody,place_support,inner_zero_right,add_zero]
lemma deriv_rotate (K : Body) (t x : ℝ) :
    deriv (angular (rotateBody K t)) x = deriv (angular K) (x+t) := by
  rw [show angular (rotateBody K t) = _ from funext (angular_rotate K t),deriv_comp_add_const]

def arc₁ (K : Body) := rotateBody K (L+π)
def arc₂ (K : Body) := rotateBody K (2*L)
def μ₀ (K : Body) := defectMeasure K
def μ₁ (K : Body) := defectMeasure (arc₁ K)
def μ₂ (K : Body) := defectMeasure (arc₂ K)

lemma arc_one (h : UnitWidth K) (x : ℝ) :
    angular (arc₁ K) x = 1-angular K (L+x) := by
  rw [arc₁,angular_rotate,show x+(L+π)=L+x+π by ring,h.angular_pi]

lemma arc_two (K : Body) (x : ℝ) :
    angular (arc₂ K) x = angular K (2*L+x) := by
  rw [arc₂,angular_rotate,add_comm]

lemma arc_nodes (h : UnitWidth K) (n : Nodes K) :
    (angular (arc₁ K) 0 = 1/2 ∧ angular (arc₁ K) L = 1/2) ∧
    (angular (arc₂ K) 0 = 1/2 ∧ angular (arc₂ K) L = 1/2) := by
  rw [arc_one h,arc_one h,arc_two,arc_two,add_zero,add_zero,← two_mul,
    show 2*L+L=0+π by unfold L; ring,h.angular_pi,n.1,n.2.1,n.2.2]
  norm_num

lemma deriv_antipodal (h : UnitWidth K) (x : ℝ) :
    deriv (angular K) (x+π) = -deriv (angular K) x := by
  rw [← deriv_comp_add_const,show (fun t => angular K (t+π)) =
    (fun t => 1-angular K t) from funext h.angular_pi,deriv_const_sub]

theorem matched_equations (h : UnitWidth K) (n : Nodes K) :
    Matched (μ₀ K) (μ₁ K) (μ₂ K) := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := arc_nodes h n
  have u : UnitWidth (arc₁ K) := h.rotate _
  have w : UnitWidth (arc₂ K) := h.rotate _
  unfold Matched Join μ₀ μ₁ μ₂
  rw [defect_b h n.1 n.2.1,defect_a u i j,defect_b u i j,defect_a w k l,
    defect_b w k l,defect_a h n.1 n.2.1,arc₁,arc₂,deriv_rotate,deriv_rotate,deriv_rotate,
    deriv_rotate,zero_add,zero_add,show L+(L+π)=2*L+π by ring,
    show L+2*L=0+π by unfold L; ring,deriv_antipodal h,deriv_antipodal h,deriv_antipodal h]
  exact ⟨by ring,by ring,by ring⟩

theorem green_representation (h : UnitWidth K) (n : Nodes K) :
    μ₀ K ≤ box L ∧ μ₁ K ≤ box L ∧ μ₂ K ≤ box L ∧ Matched (μ₀ K) (μ₁ K) (μ₂ K) ∧
    EqOn (v (μ₀ K)) (f₀ K) sector ∧ EqOn (v (μ₁ K)) (f₁ K) sector ∧
    EqOn (v (μ₂ K)) (f₂ K) sector := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := arc_nodes h n
  have u : UnitWidth (arc₁ K) := h.rotate _
  have w : UnitWidth (arc₂ K) := h.rotate _
  refine ⟨h.defect_cap,u.defect_cap,w.defect_cap,matched_equations h n,
    fun _ hx => green_sector h n.1 n.2.1 hx,?_,?_⟩
  · intro x hx
    rw [μ₁,green_sector u i j hx,arc_one h,f₁,add_comm L x,H_shift]
    ring
  · intro x hx
    rw [μ₂,green_sector w k l hx,arc_two,f₂,add_comm (2*L) x,H_period x]

lemma Edge.congr {f g : ℝ → ℝ} {y z e : ℝ} (i : Edge f y z e) (c : EqOn f g sector) :
    Edge g y z e := by
  intro x hx
  rw [← c hx]
  exact i x hx

theorem actual_linear_bound (h : UnitWidth K) (n : Nodes K) :
    linearDist K ≤ S*M (μ₀ K) (μ₁ K) (μ₂ K) := by
  obtain ⟨h₀,h₁,h₂,_,c₀,c₁,c₂⟩ := green_representation h n
  obtain ⟨y,z,t,i,j,k⟩ := green_fit h₀ h₁ h₂
  exact Fits.bound ⟨y,z,t,i.congr c₀,j.congr c₁,k.congr c₂⟩

lemma W_bound_by_dist {μ : Measure ℝ} (h : μ ≤ box L) {r : ℝ}
    (b : ∀ x ∈ sector, v μ x ≤ r) : W μ ≤ L*r := by
  have hv : IntervalIntegrable (v μ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le L_pos.le).mpr (integrable_v h le_rfl)
  have e := intervalIntegral.integral_mono_on L_pos.le hv
    (intervalIntegrable_const (c:=r)) b
  rw [integral_v h,intervalIntegral.integral_const,smul_eq_mul,sub_zero] at e
  exact e

theorem actual_mass_bound (h : UnitWidth K) (n : Nodes K) :
    M (μ₀ K) (μ₁ K) (μ₂ K) ≤ π*dist K triangle := by
  obtain ⟨a,b,c,_,i,j,k⟩ := green_representation h n
  have da : ∀ x, |angular K x-H x| ≤ dist K triangle :=
    (hausdorff_angular _ _ dist_nonneg).mp le_rfl
  have u : W (μ₀ K) ≤ L*dist K triangle := W_bound_by_dist a (fun x hx =>
    (i hx).trans_le (abs_le.mp (da x)).2)
  have w : W (μ₁ K) ≤ L*dist K triangle := W_bound_by_dist b (fun x hx =>
    (j hx).trans_le (neg_le.mp (abs_le.mp (da (L+x))).1))
  have z : W (μ₂ K) ≤ L*dist K triangle := W_bound_by_dist c (fun x hx =>
    (k hx).trans_le (abs_le.mp (da (2*L+x))).2)
  unfold M
  rw [show π=3*L by unfold L; ring]
  linarith

end Reuleaux
