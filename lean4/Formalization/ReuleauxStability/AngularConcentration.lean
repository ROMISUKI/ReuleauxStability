import Formalization.ReuleauxStability.AngularLaw

/-! The minimum and the realization assertion of Theorem 3.1, written
as integrals against the angular probability measure. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

def meanGap (K : Body) (z : ℝ) := ∫ x, angularGap z x ∂angularLaw K
def minGap (K : Body) := sInf (meanGap K '' Icc 0 π)

variable {A : Body} {z : ℝ}

lemma angle_cases (hz : z ∈ Icc 0 π) :
    ∃ x ∈ sector, z = x ∨ z = L+x ∨ z = 2*L+x := by
  rcases le_total z L with i|i
  · exact ⟨z,⟨hz.1,i⟩,Or.inl rfl⟩
  rcases le_total z (2*L) with j|j
  · exact ⟨z-L,⟨by linarith,by linarith⟩,.inr (.inl (by ring))⟩
  exact ⟨z-2*L,⟨by linarith,by linarith [hz.2,show π=3*L by unfold L; ring]⟩,
    .inr (.inr (by ring))⟩

lemma mean_charts (h : UnitWidth A) (hz : z ∈ sector) :
    meanGap A z = atFirst z A/(S*sectorMass A) ∧
    meanGap A (L+z) = atSecond z A/(S*sectorMass A) ∧
    meanGap A (2*L+z) = atThird z A/(S*sectorMass A) :=
  angular_charts h hz (f:=id) measurable_id fun _ hx =>
    (abs_of_nonneg hx.1).trans_le (hx.2.trans pi_lt_four.le)

theorem angular_minimum (h : UnitWidth A) :
    IsLeast (meanGap A '' Icc 0 π) (dispersion A) := by
  have a : μ₀ A ≤ box L := h.defect_cap
  have b : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have c : μ₂ A ≤ box L := (h.rotate _).defect_cap
  obtain ⟨x,hx,i,u⟩ := chart_min a b c
  obtain ⟨y,hy,j,v⟩ := chart_min b c a
  obtain ⟨z,hz,k,w⟩ := chart_min c a b
  have d : π=3*L := by unfold L; ring
  have p := mul_nonneg S_pos.le (sectorMass_nonneg h)
  rw [dispersion,spread,total_eq,← sectorMass,leastCost]
  constructor
  · rcases min_choice (chartMin (μ₀ A) (μ₁ A) (μ₂ A))
        (min (chartMin (μ₁ A) (μ₂ A) (μ₀ A)) (chartMin (μ₂ A) (μ₀ A) (μ₁ A))) with e|e
    · exact ⟨x,⟨hx.1,by linarith [hx.2,L_pos]⟩,by rw [e,(mean_charts h hx).1,atFirst,i]⟩
    rw [e]
    rcases min_choice (chartMin (μ₁ A) (μ₂ A) (μ₀ A)) (chartMin (μ₂ A) (μ₀ A) (μ₁ A)) with f|f
    · exact ⟨L+y,⟨add_nonneg L_pos.le hy.1,by linarith [hy.2,L_pos]⟩,
        by rw [f,(mean_charts h hy).2.1,atSecond,j]⟩
    exact ⟨2*L+z,⟨by linarith [hz.1,L_pos],by linarith [hz.2]⟩,
      by rw [f,(mean_charts h hz).2.2,atThird,k]⟩
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨s,hs,rfl|rfl|rfl⟩ := angle_cases ht
  · rw [(mean_charts h hs).1]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (u _ hs)) p
  · rw [(mean_charts h hs).2.1]
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_left _ _).trans (v s hs))) p
  rw [(mean_charts h hs).2.2]
  exact div_le_div_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (w s hs))) p

lemma minGap_eq (h : UnitWidth A) : minGap A = dispersion A := (angular_minimum h).csInf_eq

lemma matched_probability (h : UnitWidth A) (n : Nodes A) (p : 0 < d A) :
    IsProbabilityMeasure (angularLaw A) ∧ (∀ᵐ x ∂angularLaw A, x ∈ Icc 0 π) := by
  have q : 0 < sectorMass A := pos_of_mul_pos_right
    ((p.trans_le (d_le_dist _)).trans_le (matched_dist_bound h n)) (by linarith [S_pos])
  exact ⟨angular_probability h q,angular_support h q⟩

theorem theorem_3_1 (K : ℕ → Body) (h : ∀ i, UnitWidth (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    leading ≤ liminf (fun i => excess (K i)/d (K i)) atTop ∧
    ∃ m : ℕ → Motion, let U := fun i => moved (K i) (m i);
      (∀ᶠ i in atTop, Nodes (U i) ∧ dist (U i) triangle ≤ 245*d (K i) ∧
        IsProbabilityMeasure (angularLaw (U i))) ∧
      (Tendsto (fun i => excess (K i)/d (K i)) atTop (𝓝 leading) ↔
        Tendsto (fun i => minGap (U i)) atTop (𝓝 0)) := by
  obtain ⟨m,a,b⟩ := first_order_extremizers K h p t
  refine ⟨first_liminf K h p t,m,?_,?_⟩
  · exact a.mono fun i v => ⟨v.1,v.2,
      (matched_probability ((h i).move _) v.1 ((p i).trans_eq (orbit_invariant ..).symm)).1⟩
  exact b.trans (tendsto_congr' (Eventually.of_forall fun i =>
    (minGap_eq ((h i).move (m i))).symm))

theorem angular_pentagons (hz : z ∈ Icc 0 π) :
    ∃ K : ℕ → Body, (∀ i, ReuleauxPentagon (K i) ∧ Nodes (K i) ∧ 0 < d (K i) ∧
      IsProbabilityMeasure (angularLaw (K i))) ∧
      Tendsto (fun i => dist (K i) triangle) atTop (𝓝 0) ∧
      Tendsto (fun i => d (K i)) atTop (𝓝 0) ∧
      Tendsto (fun i => meanGap (K i) z) atTop (𝓝 0) ∧
      Tendsto (fun i => excess (K i)/d (K i)) atTop (𝓝 leading) := by
  have a : ∃ f : Body → ℝ, RealizablePoint f ∧
      ∀ A, UnitWidth A → meanGap A z = f A/(S*sectorMass A) := by
    obtain ⟨s,hs,rfl|rfl|rfl⟩ := angle_cases hz
    · exact ⟨_,(all_directions hs).1,fun _ h => (mean_charts h hs).1⟩
    · exact ⟨_,(all_directions hs).2.1,fun _ h => (mean_charts h hs).2.1⟩
    exact ⟨_,(all_directions hs).2.2,fun _ h => (mean_charts h hs).2.2⟩
  obtain ⟨_,⟨K,b,c,d,e,g⟩,f⟩ := a
  exact ⟨K,fun i => ⟨(b i).1,(b i).2.1,(b i).2.2,
    (matched_probability (b i).1.1 (b i).2.1 (b i).2.2).1⟩,c,d,
    e.congr' (Eventually.of_forall fun i => (f _ (b i).1.1).symm),g⟩

end Reuleaux
