import Mathlib

/-! §2. Convex bodies in the Euclidean plane, realized as the complex plane.
Their distance is Mathlib's Hausdorff distance; support values are maxima
of real inner products. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

abbrev Body := ConvexBody ℂ
def supp (K : Body) (u : ℂ) := sSup ((fun x => ⟪u,x⟫) '' (K : Set ℂ))
def UnitWidth (K : Body) := ∀ u : ℂ, ‖u‖ = 1 → supp K u + supp K (-u) = 1
def excess (K : Body) := volume.real (K : Set ℂ) - (Real.pi - Real.sqrt 3)/2

variable {K T : Body} {u x y : ℂ} {r : ℝ}

lemma supp_eq (hx : x ∈ K) (hm : ∀ y ∈ K, ⟪u,y⟫ ≤ ⟪u,x⟫) :
    supp K u = ⟪u,x⟫ := by
  unfold supp
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm _ hy⟩

lemma supp_attained (K : Body) (u : ℂ) :
    ∃ x ∈ K, supp K u = ⟪u,x⟫ ∧ ∀ y ∈ K, ⟪u,y⟫ ≤ ⟪u,x⟫ := by
  obtain ⟨x,hx,m⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (show Continuous (fun y => ⟪u,y⟫) by fun_prop).continuousOn
  exact ⟨x,hx,supp_eq hx (fun _ hy => m hy),fun _ hy => m hy⟩

lemma inner_le_supp (hx : x ∈ K) (u : ℂ) : ⟪u,x⟫ ≤ supp K u := by
  obtain ⟨_,_,h,m⟩ := supp_attained K u
  exact (m _ hx).trans_eq h.symm

lemma supp_le (b : ∀ x ∈ K, ⟪u,x⟫ ≤ r) : supp K u ≤ r := by
  obtain ⟨x,hx,h,_⟩ := supp_attained K u
  exact h.trans_le (b _ hx)

lemma unit_direction (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ⟪‖x‖⁻¹ • x,x⟫ = ‖x‖ := by
  have p := norm_pos_iff.mpr hx
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ p.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp

lemma close_point (hx : x ∈ K) (T : Body) : ∃ y ∈ T, dist x y ≤ dist K T := by
  obtain ⟨y,hy,e⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty x
  refine ⟨y,hy,e.symm.trans_le ?_⟩
  exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top

lemma supp_sub_le (K T : Body) (hu : ‖u‖ = 1) : supp K u - supp T u ≤ dist K T := by
  obtain ⟨x,hx,h,_⟩ := supp_attained K u
  obtain ⟨y,hy,le⟩ := close_point hx T
  have e := real_inner_le_norm u (x-y)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm] at e
  linarith [inner_le_supp hy u]

lemma supp_dist (K T : Body) (hu : ‖u‖ = 1) : |supp K u - supp T u| ≤ dist K T :=
  abs_le.mpr ⟨by linarith [supp_sub_le T K hu,dist_comm T K],supp_sub_le K T hu⟩

lemma point_of_support_le (T : Body) (hr : 0 ≤ r)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ⟪u,x⟫ ≤ supp T u + r) : ∃ y ∈ T, dist x y ≤ r := by
  obtain ⟨y,hy,e⟩ := exists_norm_eq_iInf_of_complete_convex
    T.nonempty T.isCompact.isComplete T.convex x
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm]
  by_cases ez : x-y = 0
  · simpa [ez] using hr
  let n := ‖x-y‖⁻¹ • (x-y)
  obtain ⟨hn,ev⟩ := unit_direction ez
  have sy : supp T n = ⟪n,y⟫ := by
    apply supp_eq hy
    intro z hz
    rw [← sub_nonpos, ← inner_sub_right]
    unfold n
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((norm_eq_iInf_iff_real_inner_le_zero T.convex hy).mp e _ hz)
  change ⟪n,x-y⟫ = ‖x-y‖ at ev
  rw [inner_sub_right] at ev
  linarith [h n hn]

lemma mem_iff_support (K : Body) :
    x ∈ K ↔ ∀ u : ℂ, ‖u‖ = 1 → ⟪u,x⟫ ≤ supp K u := by
  refine ⟨fun hx u _ => inner_le_supp hx u,fun h => ?_⟩
  obtain ⟨y,hy,le⟩ := point_of_support_le (x:=x) K (le_refl 0) (by simpa using h)
  rwa [dist_eq_zero.mp (le_antisymm le dist_nonneg)]

theorem hausdorff_support (K T : Body) (hr : 0 ≤ r) :
    dist K T ≤ r ↔ ∀ u : ℂ, ‖u‖ = 1 → |supp K u - supp T u| ≤ r := by
  refine ⟨fun le _ hu => (supp_dist K T hu).trans le, fun h => ?_⟩
  apply hausdorffDist_le_of_mem_dist hr
  · intro x hx
    apply point_of_support_le T hr
    intro u hu
    linarith [inner_le_supp (K:=K) hx u,(abs_le.mp (h u hu)).2]
  · intro x hx
    apply point_of_support_le K hr
    intro u hu
    linarith [inner_le_supp (K:=T) hx u,(abs_le.mp (h u hu)).1]

lemma supp_lipschitz (K : Body) {C : ℝ} (b : ∀ x ∈ K, ‖x‖ ≤ C) (u v : ℂ) :
    supp K u - supp K v ≤ C * dist u v := by
  obtain ⟨x,hx,h,_⟩ := supp_attained K u
  have e := real_inner_le_norm (u-v) x
  rw [inner_sub_left,← dist_eq_norm] at e
  linarith [inner_le_supp hx v,mul_le_mul_of_nonneg_left (b x hx) (dist_nonneg (x:=u) (y:=v))]

lemma continuous_supp (K : Body) : Continuous (supp K) := by
  obtain ⟨C,p,b⟩ := K.isBounded.exists_pos_norm_le
  apply (show LipschitzWith ⟨C,p.le⟩ (supp K) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq]
  have h := supp_lipschitz K b v u
  rw [dist_comm v u] at h
  exact abs_le.mpr ⟨by change -(C*dist u v) ≤ _; linarith, supp_lipschitz K b u v⟩

lemma UnitWidth.diameter (h : UnitWidth K) (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  rw [dist_eq_norm]
  by_cases e : x-y = 0
  · simp [e]
  let n := ‖x-y‖⁻¹ • (x-y)
  obtain ⟨hn,ev⟩ := unit_direction e
  have a := inner_le_supp hx n
  have b := inner_le_supp hy (-n)
  rw [inner_neg_left] at b
  change ⟪n,x-y⟫ = _ at ev
  rw [inner_sub_right] at ev
  linarith [h n hn]

theorem UnitWidth.antipodal (h : UnitWidth K) (hu : ‖u‖ = 1)
    (hx : x ∈ K) (hy : y ∈ K) (ex : supp K u = ⟪u,x⟫) (ey : supp K (-u) = ⟪-u,y⟫) :
    x-y = u := by
  have e := h u hu
  rw [ex,ey,inner_neg_left,← sub_eq_add_neg,← inner_sub_right] at e
  have b := h.diameter hx hy
  rw [dist_eq_norm] at b
  have sq := norm_sub_sq_real (x-y) u
  rw [hu,real_inner_comm,e] at sq
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (x-y),norm_nonneg (x-y-u)]

end Reuleaux
