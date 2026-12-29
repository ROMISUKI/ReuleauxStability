import Formalization.ReuleauxStability.Continuity
import Formalization.ReuleauxStability.Rigidity

/-! A compact set of representatives for the rigid-motion quotient.
Use compactness of nonempty compact subsets of a disk and the continuous
closed convex hull map. -/
noncomputable section
namespace Reuleaux
open TopologicalSpace Set Metric Real
open scoped RealInnerProductSpace

def hull (s : NonemptyCompacts ℂ) : Body where
  carrier := closedConvexHull ℝ (s : Set ℂ)
  convex' := convex_closedConvexHull
  isCompact' := by
    obtain ⟨r,hr⟩ := s.isCompact.isBounded.subset_closedBall 0
    exact (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closedConvexHull
      (closedConvexHull_min hr (convex_closedBall _ _) isClosed_closedBall)
  nonempty' := s.nonempty.mono subset_closedConvexHull

lemma hull_le (s : NonemptyCompacts ℂ) {u : ℂ} {r : ℝ}
    (b : ∀ x ∈ s, ⟪u,x⟫ ≤ r) : supp (hull s) u ≤ r := by
  apply supp_le
  have c : Convex ℝ {x | ⟪u,x⟫ ≤ r} := by
    intro x hx y hy a b ha hb hab
    change ⟪u,x⟫ ≤ r at hx
    change ⟪u,y⟫ ≤ r at hy
    change ⟪u,a • x+b • y⟫ ≤ r
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  exact fun _ hx => closedConvexHull_min (fun x hx => b x hx) c
    (isClosed_le (by fun_prop) continuous_const) hx

lemma hull_supp_le (s t : NonemptyCompacts ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    supp (hull s) u ≤ supp (hull t) u + dist s t := by
  apply hull_le
  intro x hx
  obtain ⟨y,hy,e⟩ := t.isCompact.exists_infDist_eq_dist t.nonempty x
  have le : infDist x t ≤ dist s t :=
    infDist_le_hausdorffDist_of_mem hx (edist_ne_top s t)
  have b := real_inner_le_norm u (x-y)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm,← e] at b
  have v : y ∈ hull t := subset_closedConvexHull hy
  linarith [inner_le_supp v u]

lemma hull_continuous : Continuous hull := by
  apply (show LipschitzWith 1 hull from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,hausdorff_support _ _ dist_nonneg]
  intro u hu
  exact abs_le.mpr ⟨by linarith [hull_supp_le t s hu,dist_comm t s],
    by linarith [hull_supp_le s t hu]⟩

def representatives := {K : Body | UnitWidth K ∧ (K : Set ℂ) ⊆ closedBall 0 1}

theorem compact_representatives : IsCompact representatives := by
  let A := {s : NonemptyCompacts ℂ | (s : Set ℂ) ⊆ closedBall 0 1}
  have hc : IsCompact A :=
    NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  have e : representatives = (hull '' A) ∩ {K | UnitWidth K} := by
    ext K
    constructor
    · rintro ⟨hw,hb⟩
      let s : NonemptyCompacts ℂ := ⟨⟨K,K.isCompact⟩,K.nonempty⟩
      exact ⟨⟨s,hb,ConvexBody.ext (subset_antisymm
        (closedConvexHull_min (s:=(K:Set ℂ)) (Subset.refl _) K.convex K.isClosed)
        subset_closedConvexHull)⟩,hw⟩
    · rintro ⟨⟨s,hs,rfl⟩,hk⟩
      exact ⟨hk,closedConvexHull_min hs (convex_closedBall _ _) isClosed_closedBall⟩
  rw [e]
  exact (hc.image hull_continuous).inter_right width_closed

theorem normalize_body {K : Body} (h : UnitWidth K) :
    ∃ U ∈ representatives, d U = d K ∧ excess U = excess K := by
  obtain ⟨x,hx⟩ := K.nonempty
  let g : Motion := IsometryEquiv.addRight (-x)
  refine ⟨moved K g,⟨h.move g,?_⟩,orbit_invariant K triangle g,moved_excess K g⟩
  rintro _ ⟨z,hz,rfl⟩
  change dist (z + -x) 0 ≤ 1
  rw [dist_zero_right,← sub_eq_add_neg,← dist_eq_norm]
  exact h.diameter hz hx

def level (t : ℝ) := {K : Body | UnitWidth K ∧ d K = t}
def minArea (t : ℝ) := sInf (excess '' level t)
def budget (z : ℝ) := {K : Body | UnitWidth K ∧ excess K ≤ z}
def maxDist (z : ℝ) := sSup (d '' budget z)

theorem level_minimum {t : ℝ} (ne : (level t).Nonempty) :
    ∃ K ∈ level t, excess K = minArea t ∧ ∀ T ∈ level t, excess K ≤ excess T := by
  let F := representatives ∩ {K | d K = t}
  have cp : IsCompact F := compact_representatives.inter_right (isClosed_eq d_continuous continuous_const)
  have c : ContinuousOn excess F := excess_continuous.mono fun _ h => h.1.1
  obtain ⟨T,h,hT⟩ := ne
  obtain ⟨U,hU,e,_⟩ := normalize_body h
  obtain ⟨K,hK,le⟩ := cp.exists_isMinOn ⟨U,hU,e.trans hT⟩ c
  have a : K ∈ level t := ⟨hK.1.1,hK.2⟩
  have b : ∀ T ∈ level t, excess K ≤ excess T := by
    rintro Z ⟨w,q⟩
    obtain ⟨V,hV,dv,ev⟩ := normalize_body w
    exact (show excess K ≤ excess V from le ⟨hV,dv.trans q⟩).trans_eq ev
  exact ⟨K,a,(IsLeast.csInf_eq (s:=excess '' level t)
    ⟨⟨K,a,rfl⟩,by rintro _ ⟨Z,hZ,rfl⟩; exact b _ hZ⟩).symm,b⟩

theorem budget_maximum {z : ℝ} (hz : 0 ≤ z) :
    ∃ K ∈ budget z, d K = maxDist z ∧ ∀ T ∈ budget z, d T ≤ d K := by
  let F := representatives ∩ excess ⁻¹' Iic z
  have c : ContinuousOn excess representatives := excess_continuous.mono fun _ h => h.1
  have cp : IsCompact F := c.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    compact_representatives z
  obtain ⟨U,hU,_,e⟩ := normalize_body triangle_width
  rw [show excess triangle = 0 by rw [excess,triangle_area,sub_self]] at e
  obtain ⟨K,hK,le⟩ := cp.exists_isMaxOn ⟨U,hU,e.trans_le hz⟩ d_continuous.continuousOn
  have a : K ∈ budget z := ⟨hK.1.1,hK.2⟩
  have b : ∀ T ∈ budget z, d T ≤ d K := by
    rintro Z ⟨w,q⟩
    obtain ⟨V,hV,dv,ev⟩ := normalize_body w
    exact dv.symm.trans_le (le ⟨hV,ev.trans_le q⟩)
  exact ⟨K,a,(IsGreatest.csSup_eq (s:=d '' budget z)
    ⟨⟨K,a,rfl⟩,by rintro _ ⟨Z,hZ,rfl⟩; exact b _ hZ⟩).symm,b⟩

end Reuleaux
