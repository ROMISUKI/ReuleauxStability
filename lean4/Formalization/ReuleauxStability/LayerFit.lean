import Formalization.ReuleauxStability.Cuts
import Formalization.ReuleauxStability.Penalty

/-! A finite version of the adjacent-layer fit, with outward coordinates
on both sides. The reserve after the cut is fitted by the single-kernel
interpolants. This avoids taking a limit of the maximizing normals. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter

variable {μ ν α β σ τ : Measure ℝ} {X Y x ρ T H u z : ℝ}

lemma Cut.major (c : Cut μ α β X) (hx : x ∈ sector) :
    v α x ≤ a x*P α := by
  apply (v_major c.cap hx).trans
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_sector c.cap continuous_sin)
    (integrable_sector c.cap continuous_id) ((ae_sector c.cap).mono fun _ hs => sin_le hs.1))
    (a_bounds hx).1

lemma Cut.minor (c : Cut μ α β X) (hx : x ∈ sector) (l : X ≤ x) :
    a x*(P α/2) ≤ v α x := by
  rw [P,← integral_div,← integral_const_mul,v]
  apply integral_mono_ae (integrable_sector c.cap (by fun_prop))
    (integrable_sector c.cap (by unfold G; fun_prop))
  filter_upwards [ae_cap c.core,ae_sector c.cap] with s hs q
  rw [G_right (hs.2.trans l),mul_comm]
  exact mul_le_mul_of_nonneg_right (sin_lower q) (a_bounds hx).1

lemma Cut.reserve_gain (c : Cut μ α β X) (hx : x ∈ sector) (m : 32*T ≤ mass β) :
    v β x-A x*E β ≤ E β-2*max (X-x) 0*T := by
  rcases le_total x X with q|q
  · rw [max_eq_left (sub_nonneg.mpr q)]
    linarith only [c.reserve hx q,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr q)]
  rw [max_eq_right (sub_nonpos.mpr q),mul_zero,zero_mul,sub_zero]
  exact (potential_bounds (half_cap c.outer) hx).2.trans (sub_le_self _ (dev_nn (half_cap c.outer) _))

lemma Cut.negative (c : Cut μ α β X) (hx : x ∈ sector)
    (q : X ≤ ρ) (r : ρ ≤ 1/8) (t : 0 ≤ T) (hu : 0 ≤ u) (bu : u ≤ 1)
    (i : 0 ≤ H) (j : H ≤ 2*ρ*T) (m : P α + 8*ρ*T ≤ T)
    (e : z = P α-T/2-rate u*X*T+H) :
    a x*z+b x*(u*(T/2-H)) ≤ v α x+(T/2-H) := by
  have y : 0 ≤ T/2-H := by linarith [mul_le_mul_of_nonneg_right r t]
  have l := (rate_cost hu bu c.inside.1 q t).1
  have d : 0 ≤ ρ := c.inside.1.trans q
  have g : u*(T/2-H) ≤ T/2-H := mul_le_of_le_one_left y bu
  rcases le_total X x with a₁|a₁
  · have v := c.minor hx a₁
    exact add_le_add ((mul_le_mul_of_nonneg_left (by linarith [mul_nonneg d t] : z ≤ P α/2)
      (a_bounds hx).1).trans v)
      ((mul_le_of_le_one_left (mul_nonneg hu y) (b_bounds hx).2).trans g)
  have p : 0 ≤ T/2-3*ρ*T := by linarith [mul_le_mul_of_nonneg_right r t]
  have a₂ := (mul_le_mul_of_nonneg_left (show z ≤ T/2-3*ρ*T by linarith [mul_nonneg d t])
    (a_bounds hx).1).trans (mul_le_of_le_one_left p (a_bounds hx).2)
  have a₃ := mul_le_mul (sine_approx hx (a₁.trans q) (by linarith)).2.2
    (g.trans (sub_le_self _ i)) (mul_nonneg hu y) (by positivity)
  linarith only [a₂,a₃,j,v_nonneg c.cap hx]

lemma Cut.edge_bound (c : Cut μ α β X) (hx : x ∈ sector)
    (q : X ≤ ρ) (r : ρ ≤ 1/8) (t : 0 ≤ T) (hu : 0 ≤ u) (bu : u ≤ 1)
    (i : 0 ≤ H) (j : H ≤ 2*ρ*T) (m : P α + 8*ρ*T ≤ T)
    (b : 32*T ≤ mass β) (e : z = P α-T/2-rate u*X*T+H) :
    |v μ x - (a x*z+Reuleaux.b x*(u*(T/2-H))+A x*E β)| ≤
      T/2-H+10*ρ^2*T+E β := by
  have y := congrFun c.v_eq x
  rw [Pi.add_apply] at y
  apply abs_le.mpr
  constructor
  · linarith only [y,c.negative hx q r t hu bu i j m e,
      (potential_bounds (half_cap c.outer) hx).1,mul_nonneg (sq_nonneg ρ) t]
  · linarith only [y,c.major hx,c.reserve_gain hx b,congrArg (fun v => a x*v) e,
      peak_bound hx (half_sector c.inside) q r t hu bu i j]

def layerError (X Y ρ T : ℝ) := T/2-reduction X Y T+10*ρ^2*T

theorem adjacent_layers (c : Cut μ α β X) (d : Cut ν σ τ Y)
    (p : 0 < X) (q : 0 < Y) (f : X ≤ ρ) (g : Y ≤ ρ) (r : ρ ≤ 1/8)
    (e : T = P α + P σ) (m : 8*ρ*T ≤ P α) (n : 8*ρ*T ≤ P σ)
    (l : 32*T ≤ mass β) (k : 32*T ≤ mass τ) :
    Fits (v μ) 0 (v (rev ν)) (layerError X Y ρ T+E β+E τ) := by
  let u := dir X Y
  let v' := dir Y X
  let H := reduction X Y T
  let z := P α-T/2-rate u*X*T+H
  let B := T/2-H
  have t : 0 ≤ T := e.symm ▸ add_nonneg (P_nonneg c.cap) (P_nonneg d.cap)
  have a₁ : 0 ≤ u ∧ u ≤ 1 := dir_bounds p q
  have a₂ : 0 ≤ v' ∧ v' ≤ 1 := dir_bounds q p
  have l₁ := rate_cost a₁.1 a₁.2 p.le f t
  have l₂ := rate_cost a₂.1 a₂.2 q.le g t
  have id : 2*H = rate u*X*T+rate v'*Y*T := by unfold H u v' reduction; ring
  have i : 0 ≤ H := by linarith [l₁.1,l₂.1]
  have j : H ≤ 2*ρ*T := by linarith [l₁.2,l₂.2]
  have b₀ : 0 ≤ B := by unfold B; linarith [mul_le_mul_of_nonneg_right r t]
  have b₁ := E_nn (half_cap c.outer)
  have b₂ := E_nn (half_cap d.outer)
  have s : layerError X Y ρ T = B+10*ρ^2*T := rfl
  have U : -z = P σ-T/2-rate v'*Y*T+H := by unfold z; linarith only [id,e]
  refine ⟨z+E β-E τ,-(u*B+E β),v'*B+E τ,?_,?_,?_⟩
  · intro x hx
    have b := c.edge_bound hx f r t a₁.1 a₁.2 i j (by linarith) l (show z = _ from rfl)
    rw [s,show a x*(z+E β-E τ)-Reuleaux.b x*(-(u*B+E β)) =
      a x*z+Reuleaux.b x*(u*B)+A x*E β-a x*E τ by unfold A; ring]
    rw [abs_le] at b ⊢
    unfold B
    constructor <;> linarith only [b.1,b.2,b₂,mul_nonneg (a_bounds hx).1 b₂,
      mul_le_of_le_one_left b₂ (a_bounds hx).2]
  · intro x hx
    have w : a x*u+Reuleaux.b x*v' ≤ 1 := project_dirs p q hx
    have nn := mul_nonneg (a_bounds hx).1 (add_nonneg (mul_nonneg a₁.1 b₀) b₁)
    have mm := mul_nonneg (b_bounds hx).1 (add_nonneg (mul_nonneg a₂.1 b₀) b₂)
    rw [s,Pi.zero_apply,abs_of_nonneg (by linarith only [nn,mm])]
    linarith only [mul_le_mul_of_nonneg_right w b₀,mul_le_of_le_one_left b₁ (a_bounds hx).2,
      mul_le_of_le_one_left b₂ (b_bounds hx).2,mul_nonneg (sq_nonneg ρ) t]
  · intro x hx
    have b := d.edge_bound (flip_mem hx) g r t a₂.1 a₂.2 i j (by linarith) k U
    rw [a_flip,b_flip,A_flip,abs_le] at b
    rw [s,rev_v,abs_le]
    unfold B A at *
    constructor <;> linarith only [b.1,b.2,b₁,mul_nonneg (b_bounds hx).1 b₁,
      mul_le_of_le_one_left b₁ (b_bounds hx).2]

end Reuleaux
