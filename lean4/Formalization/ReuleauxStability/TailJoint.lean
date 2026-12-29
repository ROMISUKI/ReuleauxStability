import Formalization.ReuleauxStability.TailFit

/-! A visible tail forces a strict loss in the second coefficient. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real

variable {μ ν ξ : Measure ℝ} {s δ x t z η B₁ B₂ : ℝ}

lemma E_le_W (h : μ ≤ box L) : E μ ≤ W μ :=
  mul_le_of_le_one_left (W_nonneg h) S_upper.le

lemma Window.edge (u : Window s δ) (h : μ ≤ box L) (k : ξ ≤ box L) (j : ν ≤ box L)
    (hx : x ∈ sector) (m : (1-δ/4)*s ≤ mass (core μ s))
    (q : W (outside μ s)+W (outside ξ s)+W ν ≤ δ*s^2)
    (e : E μ+E ξ+E ν = s^2/2) (l : |z| ≤ s^3)
    (a : 0 < η) (b : η ≤ 1/4) (c : (1+2*η)*s ≤ t)
    (i : B₁ ≤ η/2*s^3) (y : B₁ ≤ η/4*W (outside μ t)) (d : 200*δ*s^3 ≤ z+E ν+B₁) :
    |v μ x-(Reuleaux.a x*(E μ-E ξ+z)+Reuleaux.b x*farTrial s δ)| ≤ tailTrial s δ := by
  have o := outside_nn h s
  have r := outside_nn k s
  have w := W_nonneg j
  have p : E (outside μ s) ≤ δ*s^2 := by linarith [E_le_W (outside_cap h s)]
  have n : E ν ≤ δ*s^2 := by linarith [E_le_W j]
  refine abs_le.mpr ⟨?_,u.peak h hx m p (E_nn j) n (E_nn k) e l a b c i y d⟩
  have m₁ : E μ = E (core μ s)+E (outside μ s) := by unfold E; rw [← mul_add,core_add h]
  have r₁ := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have r₂ := mul_le_mul_of_nonneg_right u.size (sq_nonneg s)
  have l₁ : E μ-E ξ+z ≤ s^2/100 := by
    linarith only [m₁,p,n,e,r₁,r₂,core_cost h u.small,(abs_le.mp l).2,sq_nonneg s]
  have f := u.rates
  have a₁ := mul_le_mul_of_nonneg_left l₁ (a_bounds hx).1
  have a₂ := mul_le_of_le_one_left (by positivity : 0 ≤ s^2/100) (a_bounds hx).2
  have a₃ := mul_le_of_le_one_left (show 0 ≤ farTrial s δ by linarith [f.1,sq_nonneg s])
    (b_bounds hx).2
  linarith only [a₁,a₂,a₃,v_nonneg h hx,f.2.1,f.2.2.1,sq_nonneg s]

lemma Window.third (u : Window s δ) (h : ν ≤ box L) (q : W ν ≤ δ*s^2) :
    Edge (v ν) (-farTrial s δ) (farTrial s δ) (tailTrial s δ) := by
  intro x hx
  have r := mul_nonneg u.tol.le (sq_nonneg s)
  have p := u.pos
  have y : v ν x ≤ 2*δ*s^2 := by
    linarith only [v_bound h hx,mul_le_of_le_one_left (W_nonneg h) S_upper.le,q]
  have m : A x*farTrial s δ ≤ s^2/2-4*δ*s^2 := by
    have b : 0 ≤ s^2/2-4*δ*s^2 := by
      linarith [mul_le_mul_of_nonneg_right u.bound (sq_nonneg s),sq_nonneg s]
    rw [farTrial,← mul_assoc,mul_comm (A x),A_cos]
    exact mul_le_of_le_one_left b (cos_le_one _)
  have a₁ := mul_nonneg (A_nonneg hx)
    (show 0 ≤ farTrial s δ by linarith [u.rates.1,sq_nonneg s])
  rw [show Reuleaux.a x*(-farTrial s δ)-b x*farTrial s δ = -(A x*farTrial s δ) by unfold A; ring,
    sub_neg_eq_add,abs_of_nonneg (add_nonneg (v_nonneg h hx) a₁),tailTrial]
  linarith only [m,y,r,mul_le_mul_of_nonneg_right u.size (sq_nonneg s),
    mul_le_mul_of_nonneg_right u.bound (pow_nonneg p.le 3),pow_nonneg p.le 3]

lemma distribute_tail (u : Window s δ) (p : 0 < η) (l : 1000*δ ≤ η) (b : η ≤ 1/4)
    {X Y Z : ℝ} (i : 0 ≤ X) (j : 0 ≤ Y) (k : 0 ≤ Z)
    (h : 6000*δ*s^3 ≤ η*(X+Y+Z)) :
    ∃ z B₁ B₂ : ℝ, |z| ≤ s^3 ∧ B₁ ≤ η/2*s^3 ∧ B₂ ≤ η/2*s^3 ∧
      B₁ ≤ η/4*X ∧ B₂ ≤ η/4*Y ∧
      200*δ*s^3 ≤ z+S*Z+B₁ ∧ 200*δ*s^3 ≤ -z+S*Z+B₂ := by
  have r := mul_nonneg u.tol.le (pow_nonneg u.pos.le 3)
  have a := mul_le_mul_of_nonneg_right u.bound (pow_nonneg u.pos.le 3)
  have c := mul_le_mul_of_nonneg_right l (pow_nonneg u.pos.le 3)
  have d := mul_nonneg S_pos.le k
  have f := mul_nonneg p.le i
  have g := mul_nonneg p.le j
  have v := mul_nonneg p.le (pow_nonneg u.pos.le 3)
  rcases le_total (1600*δ*s^3) (η*X) with e|e
  · refine ⟨-(200*δ*s^3),400*δ*s^3,0,?_⟩
    rw [abs_le]
    split_ands <;> linarith
  rcases le_total (1600*δ*s^3) (η*Y) with w|w
  · refine ⟨200*δ*s^3,0,400*δ*s^3,?_⟩
    rw [abs_le]
    split_ands <;> linarith
  have o := mul_le_mul_of_nonneg_right (show η ≤ S by linarith [S_lower]) k
  refine ⟨0,0,0,?_⟩
  rw [abs_zero]
  split_ands <;> linarith

lemma Window.fit (u : Window s δ) (h : μ ≤ box L) (k : ξ ≤ box L) (j : ν ≤ box L)
    (m : (1-δ/4)*s ≤ mass (core μ s)) (n : (1-δ/4)*s ≤ mass (core ξ s))
    (q : W (outside μ s)+W (outside ξ s)+W ν ≤ δ*s^2) (e : E μ+E ξ+E ν = s^2/2)
    (a : 0 < η) (l : 1000*δ ≤ η) (b : η ≤ 1/4) (c : (1+2*η)*s ≤ t)
    (g : 6000*δ*s^3 ≤ η*(W (outside μ t)+W (outside ξ t)+W ν)) :
    Fits (v μ) (v ν) (v (rev ξ)) (tailTrial s δ) := by
  obtain ⟨z,X,Y,z₁,x₁,y₁,x₂,y₂,x₃,y₃⟩ := distribute_tail u a l b (outside_nn h t)
    (outside_nn k t) (W_nonneg j) g
  refine ⟨E μ-E ξ+z,-farTrial s δ,farTrial s δ,?_,
    u.third j (by linarith [outside_nn h s,outside_nn k s]),?_⟩
  · intro x hx
    rw [mul_neg,sub_neg_eq_add]
    exact u.edge h k j hx m q e z₁ a b c x₁ x₂ x₃
  · intro x hx
    have r := u.edge k h j (z:=-z) (flip_mem hx) n (by linarith) (by linarith)
      (by rwa [abs_neg]) a b c y₁ y₂ y₃
    rw [a_flip,b_flip] at r
    rw [rev_v,show Reuleaux.a x*farTrial s δ-Reuleaux.b x*(E μ-E ξ+z) =
      Reuleaux.b x*(E ξ-E μ + -z)+Reuleaux.a x*farTrial s δ by ring]
    exact r

theorem tail_penalty {A : Body} (w : UnitWidth A) (n : Nodes A) (u : Window s δ)
    (r : s = layerScale A)
    (m : (1-δ/4)*s ≤ mass (core (μ₀ A) s)) (o : (1-δ/4)*s ≤ mass (core (incident A) s))
    (q : tailWeight A s ≤ δ*s^2) (a : 0 < η) (l : 1000*δ ≤ η) (b : η ≤ 1/4)
    (c : (1+2*η)*s ≤ t) (g : 6000*δ*s^3 ≤ η*tailWeight A t) :
    linearGain A ≤ gamma-δ := by
  have e : E (μ₀ A)+E (incident A)+E (μ₁ A) = s^2/2 := by
    rw [E,E,E,incident,rev_W,← mul_add,← mul_add,add_right_comm,← M,← sectorMass,layer_total w,r]
  have f := u.fit (μ:=μ₀ A) (ν:=μ₁ A) w.defect_cap (incident_cap w) (w.rotate _).defect_cap
    m o q e a l b c g
  rw [incident,rev_rev] at f
  have d := f.bound
  rw [← actual_D w n,tailTrial] at d
  have t₁ : (1/2+100*δ)*s^3 ≤ gap A := by rw [gap,layer_total w,← r]; linarith
  have t₂ := layer_loss_upper w r u.small
  have t₃ : 2/3-leading/2 = gamma := by
    have p := leading_sq
    rw [leading_eq] at p ⊢
    linarith only [p,gamma_identity]
  rw [gain_eq w n,← r,div_le_iff₀ (pow_pos u.pos 3)]
  linarith only [mul_le_mul_of_nonneg_left t₁ leading_pos.le,t₂,
    mul_le_mul_of_nonneg_left q u.pos.le,congrArg (fun x => x*s^3) t₃,
    mul_le_mul_of_nonneg_right (show 1 ≤ leading by rw [leading_eq]; linarith [kappa_half])
      (mul_nonneg u.tol.le (pow_nonneg u.pos.le 3)),mul_nonneg u.tol.le (pow_nonneg u.pos.le 3)]

end Reuleaux
