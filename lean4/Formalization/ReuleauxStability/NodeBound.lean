import Formalization.ReuleauxStability.LayerMoments
import Formalization.ReuleauxStability.LayerFit
import Formalization.ReuleauxStability.ProfileGap

/-! A uniform cubic estimate at one node. All measures are in the
original scale. The retained pair has equal masses by construction. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set

variable {μ ν α β σ τ : Measure ℝ} {ε δ ρ T X Y θ : ℝ}

def nodeGain (μ ν : Measure ℝ) (e : ℝ) :=
  leading*e - (W μ+W ν) + interaction μ + interaction ν

lemma layer_comparison (c : Cut μ α β X) (d : Cut ν σ τ Y)
    (x : 0 < X) (y : 0 < Y) (f : X ≤ ρ) (g : Y ≤ ρ) (r : ρ ≤ 1/8)
    (e : T = P α + P σ) :
    nodeGain μ ν (layerError X Y ρ T+E β+E τ) ≤
    objective α σ X Y + 21*ρ^2*T + 2*mass β*P μ+2*mass τ*P ν := by
  have p : 0 ≤ T := e.symm ▸ add_nonneg (P_nonneg c.cap) (P_nonneg d.cap)
  have a : leading*E β = W β := by rw [E,← mul_assoc,leading_mul,one_mul]
  have b : leading*E τ = W τ := by rw [E,← mul_assoc,leading_mul,one_mul]
  have l : leading*(T/2) = kappa*T := by rw [leading_eq]; ring
  have i := (c.weights f r).1
  have j := (d.weights g r).1
  unfold nodeGain layerError objective
  rw [← e]
  linarith only [a,b,l,i,j,c.W_eq,d.W_eq,c.interaction_le,d.interaction_le,
    reduction_B x y T,congrArg (fun t => kappa*t) e,congrArg (fun t => ρ^2*t) e,
    mul_le_mul_of_nonneg_right leading_le (mul_nonneg (sq_nonneg ρ) p)]

def reduced (θ : ℝ) := gamma*(1-θ^2/8)

lemma reduced_bounds (z : θ ∈ Icc (0:ℝ) 1) : 0 ≤ reduced θ ∧ reduced θ ≤ 1 := by
  unfold reduced
  exact ⟨mul_nonneg gamma_pos.le (by nlinarith [z.1,z.2]),
    (mul_le_of_le_one_right gamma_pos.le (by nlinarith)).trans gamma_le⟩

def Under (μ ν : Measure ℝ) (ε θ : ℝ) :=
  θ = 0 ∨ min (mass μ) (mass ν) ≤ (1-θ)*ε

lemma truncated_gain (c : Cut μ α β X) (d : Cut ν σ τ Y)
    (z : θ ∈ Icc (0:ℝ) 1) (u : Under μ ν ε θ) (e : 0 < ε)
    (a : 0 < mass α) (b : mass σ = mass α) :
    let T := P α+P σ
    objective α σ X Y ≤ reduced θ*max ε (√T)*T := by
  let T := P α+P σ
  have p : 0 < √T := (sharp_profile_cap c.core d.core a b).1
  have t := sqrt_pos.mp p
  have r : objective α σ X Y ≤ gamma*√T^3 := (sharp_profile_cap c.core d.core a b).2.1
  have s : objective α σ X Y + gamma/2*√T*(√T-mass α)^2 ≤ gamma*√T^3 :=
    profile_gap c.core d.core a b
  change objective α σ X Y ≤ reduced θ*max ε (√T)*T
  rcases le_total (√T) ((1-θ/2)*ε) with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_max_left ε (√T)) (reduced_bounds z).1) t.le)
    rw [pow_succ _ 2,sq_sqrt t.le] at r
    have q : 1-θ/2 ≤ 1-θ^2/8 := by nlinarith [z.1,z.2]
    unfold reduced
    linarith only [r,mul_le_mul_of_nonneg_right h (mul_nonneg gamma_pos.le t.le),
      mul_le_mul_of_nonneg_right q (mul_nonneg (mul_nonneg gamma_pos.le e.le) t.le)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_max_right ε (√T)) (reduced_bounds z).1) t.le)
  have g : θ^2/4*T ≤ (√T-mass α)^2 := by
    rcases u with rfl|m
    · simpa using sq_nonneg (√T-mass α)
    have l : mass α ≤ (1-θ)*ε := by
      apply le_trans _ m
      exact le_min (by linarith [c.mass_eq,show 0 ≤ mass β from measureReal_nonneg])
        (by linarith [d.mass_eq,show 0 ≤ mass τ from measureReal_nonneg])
    have k : θ/2*√T ≤ √T-mass α := by
      linarith only [l,mul_le_mul_of_nonneg_left h
        (show 0 ≤ 1-θ/2 by linarith [z.2]),mul_nonneg (sq_nonneg θ) e.le]
    have y := pow_le_pow_left₀ (mul_nonneg (div_nonneg z.1 (by norm_num)) p.le) k 2
    rw [mul_pow,sq_sqrt t.le] at y
    linarith
  rw [pow_succ _ 2,sq_sqrt t.le] at s
  unfold reduced
  linarith only [s,mul_le_mul_of_nonneg_left g (mul_nonneg gamma_pos.le p.le)]

def NodeEstimate (μ ν : Measure ℝ) (ε δ θ : ℝ) :=
  ∃ e : ℝ, Fits (v μ) 0 (v (rev ν)) e ∧
    nodeGain μ ν e ≤ reduced θ*ε*(2*S*(W μ+W ν))+620*δ*ε^3

lemma node_active (h : Scale ε δ ρ) (b : 2*S*(W μ+W ν) ≤ ε^2)
    (a : P μ+P ν ≤ 12*ε^2) (c : Cut μ α β X) (d : Cut ν σ τ Y)
    (m : δ*ε ≤ mass α) (n : mass σ = mass α)
    (u : mass β ∈ Icc (δ*ε) (2*δ*ε)) (w : mass τ ∈ Icc (δ*ε) (2*δ*ε))
    (zθ : θ ∈ Icc (0:ℝ) 1) (under : Under μ ν ε θ) :
    NodeEstimate μ ν ε δ θ := by
  let T := P α+P σ
  have e : T = P α+P σ := rfl
  have p := P_nonneg (half_cap c.half)
  have q := P_nonneg (half_cap d.half)
  have z : 0 ≤ T := add_nonneg (P_nonneg c.cap) (P_nonneg d.cap)
  have t : T ≤ 12*ε^2 := by
    linarith only [e,a,c.P_eq,d.P_eq,P_nonneg (half_cap c.outer),P_nonneg (half_cap d.outer)]
  obtain ⟨x,f,i,l⟩ := c.size h (by linarith) m u.1 t
  obtain ⟨y,g,j,k⟩ := d.size h (by linarith) (n.symm ▸ m) w.1 t
  refine ⟨_,adjacent_layers c d x y f g h.small e i j l k,?_⟩
  have v := layer_comparison c d x y f g h.small e
  have r := truncated_gain c d zθ under h.pos ((mul_pos h.tol h.pos).trans_le m) n
  have le : T ≤ 2*S*(W μ+W ν)+2*ρ*T := by
    unfold T
    linarith only [(c.weights f h.small).2,(d.weights g h.small).2]
  have s := h.volume (reduced_bounds zθ).1 (reduced_bounds zθ).2 z t le b
  change objective α σ X Y ≤ reduced θ*max ε (√T)*T at r
  linarith only [r,v,s,h.errors t,mul_le_mul_of_nonneg_right u.2 p,
    mul_le_mul_of_nonneg_right w.2 q,mul_le_mul_of_nonneg_left a (mul_nonneg h.tol.le h.pos.le),
    mul_nonneg h.tol.le (pow_nonneg h.pos.le 3)]

lemma node_inactive (h : Scale ε δ ρ) (i : Half μ) (j : Half ν)
    (a : P μ+P ν ≤ 12*ε^2) (u : mass μ ≤ 3*δ*ε) (w : mass ν ≤ 3*δ*ε)
    (zθ : θ ∈ Icc (0:ℝ) 1) :
    NodeEstimate μ ν ε δ θ := by
  have p := half_cap i
  have q := half_cap j
  have f := (integrated_fit p).add (integrated_fit (rev_cap q)).rotate
  simp only [add_zero,zero_add,rev_W] at f
  refine ⟨_,f,?_⟩
  have t := mul_nonneg h.tol.le h.pos.le
  have s := mul_nonneg (mul_nonneg (reduced_bounds zθ).1 h.pos.le)
    (mul_nonneg (show 0 ≤ 2*S by linarith [S_pos]) (add_nonneg (W_nonneg p) (W_nonneg q)))
  rw [nodeGain,mul_add,← mul_assoc leading S,← mul_assoc leading S,leading_mul]
  linarith only [interaction_P p,interaction_P q,mul_le_mul_of_nonneg_right u (P_nonneg p),
    mul_le_mul_of_nonneg_right w (P_nonneg q),s,mul_le_mul_of_nonneg_left a t,
    mul_nonneg h.tol.le (pow_nonneg h.pos.le 3)]

theorem node_bound (h : Scale ε δ ρ) (i : Half μ) (j : Half ν)
    (b : 2*S*(W μ+W ν) ≤ ε^2) (m : |mass μ-mass ν| ≤ 24*ε^2)
    (zθ : θ ∈ Icc (0:ℝ) 1) (under : Under μ ν ε θ) :
    NodeEstimate μ ν ε δ θ := by
  have a : P μ+P ν ≤ 12*ε^2 := by
    linarith only [P_half i,P_half j,b,mul_le_mul_of_nonneg_right S_lower.le
      (add_nonneg (W_nonneg (half_cap i)) (W_nonneg (half_cap j))),sq_nonneg ε]
  have k : |mass μ-mass ν| ≤ δ*ε := by
    linarith only [m,mul_le_mul_of_nonneg_right h.spare h.pos.le,sq_nonneg ε]
  rw [abs_le] at k
  let z := min (mass μ) (mass ν)
  have x : z ≤ mass μ := min_le_left ..
  have y : z ≤ mass ν := min_le_right ..
  have q : mass μ ≤ z+δ*ε ∧ mass ν ≤ z+δ*ε := by
    have t := mul_nonneg h.tol.le h.pos.le
    unfold z
    rcases min_choice (mass μ) (mass ν) with e|e <;> rw [e] <;> constructor <;> linarith
  rcases le_total z (2*δ*ε) with l|l
  · exact node_inactive h i j a (by linarith [q.1]) (by linarith [q.2]) zθ
  have t := mul_nonneg h.tol.le h.pos.le
  have p : 0 ≤ z-δ*ε := by linarith
  obtain ⟨α,β,X,c,u⟩ := cut_exists i p (by linarith)
  obtain ⟨σ,τ,Y,d,v⟩ := cut_exists j p (by linarith)
  exact node_active h b a c d (by linarith) (v.trans u.symm)
    ⟨by linarith [c.mass_eq],by linarith [c.mass_eq,q.1]⟩
    ⟨by linarith [d.mass_eq],by linarith [d.mass_eq,q.2]⟩ zθ under

end Reuleaux
