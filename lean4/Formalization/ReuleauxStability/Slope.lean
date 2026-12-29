import Formalization.ReuleauxStability.Rigidity
import Formalization.ReuleauxStability.Continuity

/-! §3: the uniform lower estimate at the limiting slope. -/
noncomputable section
namespace Reuleaux
open Filter Real
open scoped Topology

def leading : ℝ := 2/√3
lemma leading_pos : 0 < leading := by unfold leading; positivity
lemma leading_mul : leading*S = 1 := by
  rw [leading,S_eq]
  have : 0 < √3 := by positivity
  field_simp

variable {K : Body}

lemma excess_upper (h : UnitWidth K) : excess K ≤ 2*π*d K := by
  obtain ⟨g,hg⟩ := move_to_best K triangle
  have b := excess_dist (h.move g) triangle_width
  rw [moved_excess,hg,show excess triangle = 0 by rw [excess,triangle_area,sub_self],sub_zero] at b
  exact (le_abs_self _).trans b

lemma matched_slope (h : UnitWidth K) (n : Nodes K) :
    leading * linearDist K ≤ sectorMass K ∧
    excess K = sectorMass K - loss K ∧
    0 ≤ loss K ∧ loss K ≤ 28 * √(sectorMass K) ^ 3 := by
  obtain ⟨a,b,c,_⟩ := green_representation h n
  refine ⟨?_,area_excess h n,Q_uniform a b c⟩
  exact (mul_le_mul_of_nonneg_left (actual_linear_bound h n) leading_pos.le).trans_eq
    (by rw [← mul_assoc,leading_mul,one_mul]; rfl)

lemma matched_comparison (h : UnitWidth K) (n : Nodes K)
    (small : dist K triangle ≤ 245*d K) :
    d K ≤ (1+S)*sectorMass K ∧ sectorMass K ≤ 245*π*d K ∧
    loss K ≤ (28*√(245*π)^3)*√(d K)^3 := by
  have b : sectorMass K ≤ 245*π*d K :=
    (actual_mass_bound h n).trans
      ((mul_le_mul_of_nonneg_left small pi_pos.le).trans_eq (by ring))
  refine ⟨(d_le_dist K).trans (matched_dist_bound h n),b,?_⟩
  apply (matched_slope h n).2.2.2.trans
  rw [mul_assoc,← mul_pow,← sqrt_mul (by positivity)]
  gcongr

theorem quantitative_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Body, UnitWidth K → d K ≤ L/48 →
      leading*d K - C*√(d K)^3 ≤ excess K := by
  obtain ⟨B,hB,lin⟩ := linearization
  have lc := leading_pos
  refine ⟨leading*B + 28*√(245*π)^3,by positivity,?_⟩
  intro K h hd
  obtain ⟨g,n,small,e⟩ := lin K h hd
  have inv : d (moved K g) = d K := orbit_invariant K triangle g
  obtain ⟨u,v,_⟩ := matched_slope (h.move g) n
  rw [moved_excess] at v
  obtain ⟨_,_,q⟩ := matched_comparison (h.move g) n (by rwa [inv])
  rw [inv] at q
  have pd := d_nonneg K
  have r : d K^2 ≤ √(d K)^3 := by
    rw [pow_succ _ 2,sq_sqrt pd]
    have s : √(d K) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [L_small])
    have a : d K ≤ √(d K) := by nlinarith [sq_sqrt pd,sqrt_nonneg (d K)]
    exact (sq _).le.trans (mul_le_mul_of_nonneg_left a pd)
  linarith only [u,v,q,mul_le_mul_of_nonneg_left (abs_le.mp e).2 lc.le,
    mul_le_mul_of_nonneg_left r (mul_nonneg lc.le hB.le)]

theorem ratio_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Body, UnitWidth K → 0 < d K → d K ≤ L/48 →
      leading - C*√(d K) ≤ excess K/d K := by
  obtain ⟨C,hC,b⟩ := quantitative_lower
  refine ⟨C,hC,fun K h p s => ?_⟩
  rw [le_div_iff₀ p]
  have e := b K h s
  rw [pow_succ _ 2,sq_sqrt p.le] at e
  linarith

theorem first_liminf (K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
    (p : ∀ i, 0 < d (K i)) (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    2/√3 ≤ liminf (fun i => excess (K i)/d (K i)) atTop := by
  let R := fun i => excess (K i)/d (K i)
  have ub : IsBoundedUnder (· ≤ ·) atTop R :=
    ⟨2*π,eventually_map.mpr (Eventually.of_forall fun i =>
      (div_le_iff₀ (p i)).mpr (excess_upper (h i)))⟩
  have lb : IsBoundedUnder (· ≥ ·) atTop R :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun i =>
      div_nonneg (blaschke_lebesgue (h i)).1 (p i).le)⟩
  obtain ⟨C,_,le⟩ := ratio_lower
  have lim : Tendsto (fun i => leading - C*√(d (K i))) atTop (𝓝 leading) := by
    simpa using (tendsto_const_nhds (x:=leading)).sub ((tendsto_const_nhds (x:=C)).mul t.sqrt)
  apply (le_liminf_iff ub.isCoboundedUnder_ge lb).mpr
  intro a ha
  filter_upwards [lim.eventually (Ioi_mem_nhds ha),
    t.eventually (Iio_mem_nhds (show 0 < L/48 from div_pos L_pos (by norm_num)))] with i hi hs
  exact lt_of_lt_of_le hi (le _ (h i) (p i) (le_of_lt hs))

end Reuleaux
