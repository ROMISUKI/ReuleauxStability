import Formalization.ReuleauxStability.Support

/-! §1. Existence of a closest rigid copy. Compactness is taken in the
finite-dimensional space of linear maps and translations. Reflections
are included. -/
noncomputable section
namespace Reuleaux
open Set Metric

abbrev Motion := ℂ ≃ᵢ ℂ
abbrev Operator := ℂ →L[ℝ] ℂ

def moved (K : Body) (g : Motion) : Body where
  carrier := g '' (K : Set ℂ)
  convex' := K.convex.affine_image g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  isCompact' := K.isCompact.image g.continuous
  nonempty' := K.nonempty.image _

def transform (K : Body) (p : Operator × ℂ) : Body where
  carrier := (fun x => p.2 + p.1 x) '' (K : Set ℂ)
  convex' := by
    have h := (K.convex.linear_image p.1.toLinearMap).vadd p.2
    change Convex ℝ ((fun x => p.2 + x) '' (p.1 '' (K : Set ℂ))) at h
    rw [image_image] at h
    exact h
  isCompact' := K.isCompact.image (by fun_prop)
  nonempty' := K.nonempty.image _

def orthogonalMaps := {A : Operator | ∀ x, ‖A x‖ = ‖x‖}

lemma orthogonal_compact : IsCompact orthogonalMaps := by
  apply (isCompact_closedBall (0 : Operator) 1).of_isClosed_subset
  · rw [show orthogonalMaps = ⋂ x : ℂ, {A : Operator | ‖A x‖ = ‖x‖} by
      ext; simp [orthogonalMaps]]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · intro A h
    rw [mem_closedBall,dist_zero_right]
    exact A.opNorm_le_bound zero_le_one (fun x => by rw [h x,one_mul])

lemma transform_dist (K : Body) {C : ℝ} (hc : 0 < C) (b : ∀ x ∈ K, ‖x‖ ≤ C)
    (p q : Operator × ℂ) : dist (transform K p) (transform K q) ≤ (1+C)*dist p q := by
  have e : ∀ x ∈ K, dist (p.2+p.1 x) (q.2+q.1 x) ≤ (1+C)*dist p q := by
    intro x hx
    apply (dist_add_add_le ..).trans
    have e' : dist (p.1 x) (q.1 x) ≤ dist p.1 q.1 * C := by
      rw [dist_eq_norm,dist_eq_norm,← sub_apply]
      exact ((p.1-q.1).le_opNorm x).trans (mul_le_mul_of_nonneg_left (b x hx) (norm_nonneg _))
    rw [Prod.dist_eq]
    nlinarith only [e',le_max_right (dist p.1 q.1) (dist p.2 q.2),
      mul_le_mul_of_nonneg_right (le_max_left (dist p.1 q.1) (dist p.2 q.2)) hc.le]
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,e x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(dist_comm _ _).trans_le (e x hx)⟩

lemma transform_continuous (K : Body) : Continuous (transform K) := by
  obtain ⟨C,p,b⟩ := K.isBounded.exists_pos_norm_le
  exact (show LipschitzWith ⟨1+C,by positivity⟩ (transform K) from
    LipschitzWith.of_dist_le_mul (transform_dist K p b)).continuous

def parameters (g : Motion) : Operator × ℂ :=
  (g.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap, g 0)

lemma parameters_orthogonal (g : Motion) : (parameters g).1 ∈ orthogonalMaps :=
  fun x => g.toRealLinearIsometryEquiv.norm_map x

lemma transform_parameters (T : Body) (g : Motion) :
    transform T (parameters g) = moved T g := by
  have e : (fun x => (parameters g).2 + (parameters g).1 x) = (g : ℂ → ℂ) := by
    funext x
    change g 0 + g.toRealLinearIsometryEquiv x = _
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    abel
  apply ConvexBody.ext
  exact congrArg (fun f => f '' (T : Set ℂ)) e

lemma realize_transform (T : Body) (p : Operator × ℂ) (h : p.1 ∈ orthogonalMaps) :
    ∃ g : Motion, moved T g = transform T p := by
  have iso : Isometry p.1 := Isometry.of_dist_eq (fun x y => by
    rw [dist_eq_norm,← map_sub, h,dist_eq_norm])
  have sur : Function.Surjective p.1 :=
    LinearMap.surjective_of_injective (f:=p.1.toLinearMap) iso.injective
  let r : Motion := ⟨Equiv.ofBijective _ ⟨iso.injective,sur⟩,iso⟩
  exact ⟨r.trans (IsometryEquiv.addLeft p.2),rfl⟩

@[simp] lemma moved_refl (K : Body) : moved K (IsometryEquiv.refl ℂ) = K := by
  apply ConvexBody.ext
  exact image_id _

theorem best_motion (K T : Body) :
    ∃ g : Motion, ∀ g' : Motion, dist K (moved T g) ≤ dist K (moved T g') := by
  obtain ⟨C,c,b⟩ := K.isBounded.exists_pos_norm_le
  obtain ⟨x,hx⟩ := T.nonempty
  let R := C + dist K T + ‖x‖
  let s := orthogonalMaps ×ˢ closedBall (0:ℂ) R
  have small : ∀ g : Motion, dist K (moved T g) ≤ dist K T → parameters g ∈ s := by
    intro g e
    refine ⟨parameters_orthogonal g,?_⟩
    have gx : g x ∈ moved T g := ⟨x,hx,rfl⟩
    obtain ⟨y,hy,d⟩ := close_point gx K
    rw [dist_comm (moved T g) K] at d
    change dist (g 0) 0 ≤ R
    have dd := dist_triangle (g 0) (g x) y
    rw [g.dist_eq,dist_zero_left] at dd
    have d' := dist_triangle (g 0) y 0
    rw [dist_zero_right y] at d'
    unfold R
    linarith [b y hy]
  have start := small (IsometryEquiv.refl ℂ) (by simp)
  obtain ⟨p,hp,minp⟩ := (orthogonal_compact.prod (isCompact_closedBall (0:ℂ) R)).exists_isMinOn
    (show s.Nonempty from ⟨_,start⟩)
    (show Continuous (fun p => dist K (transform T p)) from
      continuous_const.dist (transform_continuous T)).continuousOn
  obtain ⟨g,hg⟩ := realize_transform T p hp.1
  refine ⟨g, fun g' => ?_⟩
  rw [hg]
  by_cases e : dist K (moved T g') ≤ dist K T
  · rw [← transform_parameters]
    exact minp (small _ e)
  have v : dist K (transform T p) ≤ dist K (transform T (parameters (IsometryEquiv.refl ℂ))) :=
    minp start
  rw [transform_parameters,moved_refl] at v
  exact v.trans (le_of_not_ge e)

def orbitDist (T K : Body) := ⨅ g : Motion, dist K (moved T g)

theorem orbit_min (T K : Body) : ∃ g : Motion, orbitDist T K = dist K (moved T g) := by
  obtain ⟨g,hg⟩ := best_motion K T
  unfold orbitDist
  refine ⟨g, IsLeast.csInf_eq ?_⟩
  exact ⟨⟨g,rfl⟩,by rintro _ ⟨t,rfl⟩; exact hg t⟩

lemma orbit_le (T K : Body) (g : Motion) : orbitDist T K ≤ dist K (moved T g) :=
  ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact dist_nonneg⟩ g

lemma orbit_lipschitz (T : Body) : LipschitzWith 1 (orbitDist T) := by
  have h : ∀ K U, orbitDist T K ≤ dist K U + orbitDist T U := by
    intro K U
    obtain ⟨g,hg⟩ := orbit_min T U
    rw [hg]
    exact (orbit_le T K g).trans (dist_triangle _ _ _)
  apply LipschitzWith.of_dist_le_mul
  intro K U
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_le.mpr ⟨by linarith [h U K,dist_comm U K], by linarith [h K U]⟩

end Reuleaux
