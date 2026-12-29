import Formalization.ReuleauxStability.Compactness
import Formalization.ReuleauxStability.Slope

/-! Existence statements in Theorem 1.1. A Minkowski path from the
triangle to the disk fills an interval of distances. -/
noncomputable section
namespace Reuleaux
open Set Real Filter MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology

def interpolate (K T : Body) (s : ℝ) := (1-s) • K + s • T

lemma interpolate_support (K T : Body) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : ℂ) :
    supp (interpolate K T s) u = (1-s)*supp K u + s*supp T u := by
  obtain ⟨x,hx,e,a⟩ := supp_attained K u
  obtain ⟨y,hy,f,b⟩ := supp_attained T u
  have m : (1-s) • x + s • y ∈ interpolate K T s :=
    ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,rfl⟩
  rw [supp_eq m,inner_add_right,real_inner_smul_right,real_inner_smul_right,e,f]
  rintro _ ⟨_,⟨z,hz,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  simp only [inner_add_right,real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (a _ hz) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (b _ hw) hs.1)

lemma interpolate_width {K T : Body} (h : UnitWidth K) (k : UnitWidth T)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : UnitWidth (interpolate K T s) := by
  intro u hu
  rw [interpolate_support _ _ hs,interpolate_support _ _ hs]
  linear_combination (1-s)*h u hu + s*k u hu

lemma interpolate_continuous (K T : Body) :
    ContinuousOn (interpolate K T) (Icc 0 1) := by
  apply (show LipschitzOnWith ⟨dist K T,dist_nonneg⟩ (interpolate K T) _ from ?_).continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  change dist _ _ ≤ dist K T * dist s t
  rw [hausdorff_support _ _ (by positivity)]
  intro u hu
  rw [interpolate_support _ _ hs,interpolate_support _ _ ht,
    show (1-s)*supp K u + s*supp T u-((1-t)*supp K u+t*supp T u) =
      (supp T u - supp K u)*(s-t) by ring,abs_mul,abs_sub_comm (supp T u),Real.dist_eq]
  exact mul_le_mul_of_nonneg_right (supp_dist K T hu) (abs_nonneg _)

def roundPath := interpolate triangle (rotateBody triangle π)

lemma round_width {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : UnitWidth (roundPath s) :=
  interpolate_width triangle_width (triangle_width.rotate _) hs

lemma round_start : d (roundPath 0) = 0 := by
  have e : roundPath 0 = triangle := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    rw [hausdorff_support _ _ le_rfl]
    intro u _
    simp [roundPath,interpolate_support _ _ (show (0:ℝ) ∈ Icc 0 1 by simp)]
  rw [e,d_zero_iff]
  exact ⟨IsometryEquiv.refl ℂ,(moved_refl _).symm⟩

lemma round_end : 0 < d (roundPath (1/2)) := by
  have mem : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h := round_width mem
  have a : angular (roundPath (1/2)) = fun _ => 1/2 := by
    funext x
    rw [roundPath,angular,interpolate_support _ _ mem]
    change (1-1/2)*angular triangle x + 1/2*angular (rotateBody triangle π) x = _
    rw [angular_rotate,triangle_width.angular_pi]
    ring
  have p : 0 < excess (roundPath (1/2)) := by
    rw [excess,area_formula h]
    unfold radius
    rw [a,deriv_const',deriv_const']
    rw [intervalIntegral.integral_const,smul_eq_mul]
    have le : 1.7 ≤ √3 := by nlinarith [sqrt_nonneg 3,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    linarith [pi_lt_d2]
  exact lt_of_le_of_ne (d_nonneg _) fun e => p.ne ((blaschke_lebesgue h).2.mpr e.symm).symm

theorem small_levels :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∃ K : Body, UnitWidth K ∧ d K = t ∧
      excess K = minArea t ∧ ∀ T : Body, UnitWidth T → d T = t → excess K ≤ excess T := by
  refine ⟨_,round_end,fun t ht => ?_⟩
  have sub : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have c : ContinuousOn (fun x => d (roundPath x)) (Icc 0 (1/2)) :=
    d_continuous.comp_continuousOn ((interpolate_continuous _ _).mono sub)
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) c
    (show t ∈ Icc (d (roundPath 0)) _ by rwa [round_start])
  obtain ⟨K,⟨h,hK⟩,b,le⟩ := level_minimum (t:=t) ⟨_,round_width (sub hs),e⟩
  exact ⟨K,h,hK,b,fun T u v => le T ⟨u,v⟩⟩

theorem small_excess_small_distance (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : Body, UnitWidth K → excess K ≤ δ → d K < ε := by
  let F := representatives ∩ {K | ε ≤ d K}
  have cp : IsCompact F := compact_representatives.inter_right (isClosed_le continuous_const d_continuous)
  have c : ContinuousOn excess F := excess_continuous.mono fun _ h => h.1.1
  by_cases hn : F.Nonempty
  · obtain ⟨U,hU,b⟩ := cp.exists_isMinOn hn c
    have p : 0 < excess U := by
      obtain ⟨nn,eq⟩ := blaschke_lebesgue hU.1.1
      exact lt_of_le_of_ne nn fun e => (hε.trans_le hU.2).ne' (eq.mp e.symm)
    refine ⟨excess U/2,by positivity,fun K h v => ?_⟩
    by_contra! ge
    obtain ⟨T,ht,dT,eT⟩ := normalize_body h
    have m : excess U ≤ excess T := b ⟨ht,ge.trans_eq dT.symm⟩
    linarith
  · refine ⟨1,one_pos,fun K h _ => ?_⟩
    by_contra! ge
    obtain ⟨T,ht,dT,_⟩ := normalize_body h
    exact hn ⟨T,ht,ge.trans_eq dT.symm⟩

theorem inverse_tends_zero : Tendsto maxDist (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,p,b⟩ := small_excess_small_distance ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p)] with z hz hz'
  obtain ⟨K,⟨h,e⟩,v,_⟩ := budget_maximum (show 0 < z from hz).le
  rw [← v,Real.dist_eq,sub_zero,abs_of_nonneg (d_nonneg _)]
  exact b K h (e.trans (le_of_lt hz'))

end Reuleaux
