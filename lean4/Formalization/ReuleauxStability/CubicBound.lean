import Formalization.ReuleauxStability.NodeBound
import Formalization.ReuleauxStability.FirstOrder
import Formalization.ReuleauxStability.SharpFamily

/-! The universal side of the second coefficient. Combine the three
adjacent-layer fits before passing to the rigid-motion quotient. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ ν ξ : Measure ℝ} {ε δ ρ θ : ℝ}

lemma at_node (h : μ ≤ box L) (k : ξ ≤ box L) (j : Join ξ μ)
    (s : Scale ε δ ρ) (b : 2*S*(W μ+W ξ) ≤ ε^2)
    (z : θ ∈ Icc (0:ℝ) 1) (u : Under (left μ) (right ξ) ε θ) :
    NodeEstimate (left μ) (right ξ) ε δ θ := by
  have l := half_cap (right_half h)
  have r := half_cap (left_cap k)
  have d : W μ+W ξ ≤ ε^2 := by
    linarith only [b,mul_le_mul_of_nonneg_right S_lower.le
      (add_nonneg (W_nonneg h) (W_nonneg k)),sq_nonneg ε]
  refine node_bound s (left_cap h) (right_half k) ?_ ?_ z u
  · apply le_trans _ b
    apply mul_le_mul_of_nonneg_left _ (by linarith [S_pos])
    linarith only [halves_W h,halves_W k,W_nonneg l,W_nonneg r]
  · exact (node_balance h k j).trans (mul_le_mul_of_nonneg_left d (by norm_num))

lemma cross_error (h : μ ≤ box L) (s : Scale ε δ ρ) (b : W μ ≤ ε^2) :
    interaction μ ≤ interaction (left μ) + interaction (right μ) + 2*δ*ε^3 := by
  apply (halves_interaction h).trans
  linarith only [pow_le_pow_left₀ (W_nonneg h) b 2,
    mul_le_mul_of_nonneg_right s.spare (pow_nonneg s.pos.le 3),show 0 ≤ ε^4 by positivity]

theorem cubic_gap (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) (s : Scale ε δ ρ) (eq : ε^2 = 2*S*M μ ν ξ)
    (zθ : θ ∈ Icc (0:ℝ) 1) (u₀ : Under (left μ) (right ξ) ε θ)
    (u₁ : Under (left ν) (right μ) ε θ) (u₂ : Under (left ξ) (right ν) ε θ) :
    leading*D (v μ) (v ν) (v ξ) - (M μ ν ξ-Q μ ν ξ) ≤ (reduced θ+1866*δ)*ε^3 := by
  have a := W_nonneg h
  have b := W_nonneg k
  have c := W_nonneg l
  have p : 0 ≤ 2*S := by linarith [S_pos]
  have d : M μ ν ξ ≤ ε^2 := by
    rw [eq]
    exact le_mul_of_one_le_left (add_nonneg (add_nonneg a b) c) (by linarith [S_lower])
  obtain ⟨e₀,f₀,g₀⟩ := at_node h l j.2.2 s (eq.symm ▸
    mul_le_mul_of_nonneg_left (show W μ+W ξ ≤ M μ ν ξ by unfold M; linarith) p) zθ u₀
  obtain ⟨e₁,f₁,g₁⟩ := at_node k h j.1 s (eq.symm ▸
    mul_le_mul_of_nonneg_left (show W ν+W μ ≤ M μ ν ξ by unfold M; linarith) p) zθ u₁
  obtain ⟨e₂,f₂,g₂⟩ := at_node l k j.2.1 s (eq.symm ▸
    mul_le_mul_of_nonneg_left (show W ξ+W ν ≤ M μ ν ξ by unfold M; linarith) p) zθ u₂
  have f := (f₀.add f₁.rotate.rotate).add f₂.rotate
  simp only [add_zero,zero_add,halves_v h,add_comm (v (rev (right ξ))),halves_v l,halves_v k] at f
  have sum : leading*D (v μ) (v ν) (v ξ) ≤ leading*(e₀+e₁+e₂) :=
    mul_le_mul_of_nonneg_left f.bound leading_pos.le
  have t : (W (left μ)+W (right ξ))+(W (left ν)+W (right μ))+(W (left ξ)+W (right ν)) =
      M μ ν ξ := by unfold M; linarith only [halves_W h,halves_W k,halves_W l]
  have y := congrArg (fun x => reduced θ*ε*(2*S*x)) t
  have z := congrArg (fun x => reduced θ*ε*x) eq
  unfold nodeGain at g₀ g₁ g₂
  unfold M at d
  unfold Q
  linarith only [t,y,z,g₀,g₁,g₂,sum,cross_error h s (by linarith),
    cross_error k s (by linarith),cross_error l s (by linarith)]

theorem cubic_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) (s : Scale ε δ ρ) (eq : ε^2 = 2*S*M μ ν ξ) :
    leading*D (v μ) (v ν) (v ξ) - (M μ ν ξ-Q μ ν ξ) ≤ (gamma+1866*δ)*ε^3 := by
  simpa [reduced] using cubic_gap h k l j s eq (show (0:ℝ) ∈ Icc 0 1 by simp)
    (.inl rfl) (.inl rfl) (.inl rfl)

lemma mass_scale {K : Body} (w : UnitWidth K) (n : Nodes K) (p : 0 < d K)
    (b : dist K triangle ≤ 245*d K) (a : excess K ≤ leading*d K) :
    0 < √(2*S*sectorMass K) ∧
    √(2*S*sectorMass K) ≤ √(2+2*S*(28*√(245*π)^3)*√(d K))*√(d K) := by
  obtain ⟨u,_,v⟩ := matched_comparison w n b
  have m : 0 < sectorMass K := pos_of_mul_pos_right (p.trans_le u) (by linarith [S_pos])
  have s := S_pos
  refine ⟨by positivity,?_⟩
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  rw [pow_succ (√(d K)) 2,sq_sqrt p.le] at v
  have r : sectorMass K ≤ leading*d K+(28*√(245*π)^3)* (d K*√(d K)) := by
    linarith only [(matched_slope w n).2.1,a,v]
  linarith only [mul_le_mul_of_nonneg_left r s.le,congrArg (fun y => y*d K) leading_mul]

lemma comparison_limit (C δ : ℝ) :
    Tendsto (fun t : ℝ => (gamma+1866*δ)*√(2+2*S*(28*√(245*π)^3)*√t)^3 + leading*C*√t)
      (𝓝[>] 0) (𝓝 ((gamma+1866*δ)*√2^3)) := by
  have i : Tendsto (fun t : ℝ => √(2+2*S*(28*√(245*π)^3)*√t)) (𝓝[>] 0) (𝓝 (√2)) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).add
      ((tendsto_const_nhds (x:=2*S*(28*√(245*π)^3))).mul right_zero.sqrt)).sqrt
  simpa using ((tendsto_const_nhds (x:=gamma+1866*δ)).mul (i.pow 3)).add
    ((tendsto_const_nhds (x:=leading*C)).mul right_zero.sqrt)

theorem universal_gain (b : ℝ) (hb : beta < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ K : Body, UnitWidth K → d K = t →
      leading*t-excess K < b*√t^3 := by
  obtain ⟨C,_,lin⟩ := linearization
  have u : Tendsto (fun δ : ℝ => (gamma+1866*δ)*√2^3) (𝓝[>] 0) (𝓝 beta) := by
    simpa only [mul_zero,add_zero,beta,mul_comm gamma] using
      ((tendsto_const_nhds (x:=gamma)).add ((tendsto_const_nhds (x:=(1866:ℝ))).mul
        right_zero)).mul (tendsto_const_nhds (x:=√2^3))
  obtain ⟨δ,hδ,hb'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (u.eventually (Iio_mem_nhds hb))).exists
  obtain ⟨η,hη,q⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (scale_exists hδ)
  have z : Tendsto (fun t : ℝ => √(2+2*S*(28*√(245*π)^3)*√t)*√t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=(2:ℝ))).add
      ((tendsto_const_nhds (x:=2*S*(28*√(245*π)^3))).mul right_zero.sqrt)).sqrt.mul right_zero.sqrt)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < L/48 by linarith [L_pos]),
    z.eventually (Iio_mem_nhds (show 0 < η from hη)),
    (comparison_limit C δ).eventually (Iio_mem_nhds hb')] with t ht hr hc
  intro K w e
  have p := ht.1
  rcases le_total (excess K) (leading*t) with a|a
  · obtain ⟨g,n,m,l⟩ := lin K w (e.trans_le ht.2.le)
    rw [e] at m l
    have inv : d (moved K g) = t := (orbit_invariant K triangle g).trans e
    have s := mass_scale (w.move g) n (p.trans_eq inv.symm) (by rwa [inv])
      (by rwa [moved_excess,inv])
    rw [inv] at s
    obtain ⟨ρ,scale⟩ := q (show √(2*S*sectorMass (moved K g)) ∈ Ioo 0 η from
      ⟨s.1,s.2.trans_lt hr⟩)
    obtain ⟨i,j,k,r,_⟩ := green_representation (w.move g) n
    have v := cubic_bound i j k r scale (sq_sqrt (le_of_lt (sqrt_pos.mp s.1)))
    rw [← actual_D (w.move g) n,← area_excess (w.move g) n,moved_excess] at v
    have pos := gamma_pos
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) s.2 3)
      (show 0 ≤ gamma+1866*δ by positivity)
    rw [mul_pow] at d
    have eq : √t*√t^3 = t^2 := by rw [← pow_succ',show 3+1=2*2 by decide,pow_mul,sq_sqrt p.le]
    have last := mul_lt_mul_of_pos_right (show
      (gamma+1866*δ)*√(2+2*S*(28*√(245*π)^3)*√t)^3 + leading*C*√t < b from hc)
      (pow_pos (sqrt_pos.mpr p) 3)
    linarith only [last,v,d,congrArg (fun x => leading*C*x) eq,
      mul_le_mul_of_nonneg_left (abs_le.mp l).2 leading_pos.le]
  · exact (sub_nonpos.mpr a).trans_lt (mul_pos (beta_pos.trans hb) (pow_pos (sqrt_pos.mpr p) 3))

end Reuleaux
