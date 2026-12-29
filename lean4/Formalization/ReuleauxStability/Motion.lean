import Formalization.ReuleauxStability.Regularity
import Formalization.ReuleauxStability.Orbit

/-! Transformation rules for support functions and distance to a rigid orbit. -/
noncomputable section
namespace Reuleaux
open Real Set Metric
open scoped RealInnerProductSpace

lemma moved_twice (K : Body) (g r : Motion) : moved (moved K g) r = moved K (g.trans r) := by
  apply ConvexBody.ext
  exact image_image ..

lemma moved_dist (K T : Body) (g : Motion) : dist (moved K g) (moved T g) = dist K T :=
  hausdorffDist_image g.isometry

lemma moved_cancel (K : Body) (g : Motion) : moved (moved K g) g.symm = K := by
  have eq : g.trans g.symm = IsometryEquiv.refl ℂ := IsometryEquiv.ext (g.symm_apply_apply)
  rw [moved_twice,eq,moved_refl]

lemma orbit_invariant (K T : Body) (g : Motion) : orbitDist T (moved K g) = orbitDist T K := by
  have le : ∀ (K : Body) (g : Motion), orbitDist T (moved K g) ≤ orbitDist T K := by
    intro K g
    obtain ⟨r,hr⟩ := orbit_min T K
    rw [hr, ← moved_dist _ _ g,moved_twice]
    exact orbit_le _ _ _
  apply le_antisymm (le K g)
  simpa only [moved_cancel] using le (moved K g) g.symm

lemma move_to_best (K T : Body) : ∃ g : Motion, dist (moved K g) T = orbitDist T K := by
  obtain ⟨g,hg⟩ := orbit_min T K
  exact ⟨g.symm, by rw [hg,← moved_dist K (moved T g) g.symm,moved_cancel]⟩

lemma moved_supp (K : Body) (g : Motion) (u : ℂ) :
    supp (moved K g) u = supp K (g.toRealLinearIsometryEquiv.symm u) + ⟪u,g 0⟫ := by
  let A := g.toRealLinearIsometryEquiv
  have e : ∀ x : ℂ, ⟪u,g x⟫ = ⟪A.symm u,x⟫ + ⟪u,g 0⟫ := by
    intro x
    have t := A.inner_map_map (A.symm u) x
    rw [A.apply_symm_apply] at t
    change ⟪u,g.toRealLinearIsometryEquiv x⟫ = _ at t
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,inner_sub_right] at t
    linarith
  obtain ⟨x,hx,h₁,h₂⟩ := supp_attained K (A.symm u)
  rw [supp_eq (show g x ∈ moved K g from ⟨x,hx,rfl⟩), e, h₁]
  rintro _ ⟨y,hy,rfl⟩
  rw [e y,e x]
  exact add_le_add (h₂ y hy) le_rfl

lemma UnitWidth.move {K : Body} (h : UnitWidth K) (g : Motion) : UnitWidth (moved K g) := by
  intro u hu
  rw [moved_supp,moved_supp,map_neg,inner_neg_left]
  linarith [h (g.toRealLinearIsometryEquiv.symm u) (by rwa [LinearIsometryEquiv.norm_map])]

def place (φ : ℝ) (p : ℂ) : Motion :=
  IsometryEquiv.mk' (fun z => normal (-φ)*z + p) (fun z => normal φ*(z-p))
    (by intro z; rw [← mul_assoc,← normal_add,neg_add_cancel,normal_zero,one_mul,sub_add_cancel])
    (Isometry.of_dist_eq (by
      intro x y
      rw [dist_add_right,dist_eq_norm,← mul_sub,norm_mul,normal_norm,one_mul,dist_eq_norm]))

lemma place_apply (φ : ℝ) (p z : ℂ) : place φ p z = normal (-φ)*z + p := rfl

lemma place_support (K : Body) (φ : ℝ) (p : ℂ) (x : ℝ) :
    angular (moved K (place φ p)) x = angular K (x+φ) + ⟪normal x,p⟫ := by
  have e : (place φ p).toRealLinearIsometryEquiv.symm (normal x) = normal (x+φ) := by
    apply (place φ p).toRealLinearIsometryEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,
       place_apply,place_apply,mul_zero,zero_add,add_sub_cancel_right,← normal_add,
       show -φ+(x+φ)=x by ring]
  rw [angular,moved_supp,e,place_apply,mul_zero,zero_add,angular]

theorem hausdorff_angular (K T : Body) {r : ℝ} (hr : 0 ≤ r) :
    dist K T ≤ r ↔ ∀ x, |angular K x - angular T x| ≤ r := by
  rw [hausdorff_support K T hr]
  refine ⟨fun h x => h _ (normal_norm x),fun h u hu => ?_⟩
  simpa [angular,normal_arg hu] using h u.arg

end Reuleaux
