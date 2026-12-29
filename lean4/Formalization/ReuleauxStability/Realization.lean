import Formalization.ReuleauxStability.Enclosure

/-! From joined measures to an actual compact convex body of width one,
including its area, sector mass and linearized distance. -/
noncomputable section
namespace Reuleaux
open Set Real MeasureTheory Metric
open scoped RealInnerProductSpace

variable {μ ν ξ : Measure ℝ} {K : Body}

lemma strip_closed (μ : Measure ℝ) (z : ℝ) : IsClosed (stripSet μ z) := by
  apply isClosed_biInter
  intro x _
  exact isClosed_Icc.preimage (show Continuous (fun p => harmonic p (x+z)) by
    unfold harmonic; fun_prop)

lemma strip_convex (μ : Measure ℝ) (z : ℝ) : Convex ℝ (stripSet μ z) := by
  intro p hp q hq a b ha hb ab
  rw [mem_strip] at hp hq ⊢
  intro x hx
  have r := (convex_Icc (arcH μ x-1) (arcH μ x)) (hp x hx) (hq x hx) ha hb ab
  simpa only [harmonic,inner_add_right,real_inner_smul_right,smul_eq_mul,window] using r

lemma three_normals {P : ℝ → Prop} (p : Function.Periodic P π)
    (u : ∀ x ∈ sector, P (x+0)) (v : ∀ x ∈ sector, P (x+(0-2*L)))
    (w : ∀ x ∈ sector, P (x+(0+2*L))) : ∀ x, P x := by
  refine three_sectors p (by simpa using u) ?_ ?_
  · intro x hx
    rw [show L+x=x+(0-2*L)+π by unfold L; ring,p _]
    exact v _ hx
  · intro x hx
    rw [add_comm]
    simpa only [zero_add] using w _ hx

lemma region_diameter {p q : ℂ} (hp : p ∈ region μ ν ξ 0) (hq : q ∈ region μ ν ξ 0) :
    dist p q ≤ 1 := by
  let F := fun x => |harmonic p x - harmonic q x| ≤ 1
  have per : Function.Periodic F π := by
    intro x
    simp only [F,harmonic,normal_pi,inner_neg_left,neg_sub_neg,abs_sub_comm]
  have le : ∀ m z, p ∈ stripSet m z → q ∈ stripSet m z → ∀ x ∈ sector, F (x+z) := by
    intro m z i j x hx
    obtain ⟨a,b⟩ := mem_strip.mp i x hx
    obtain ⟨c,d⟩ := mem_strip.mp j x hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bd := three_normals per (le _ _ hp.1 hq.1) (le _ _ hp.2.1 hq.2.1)
    (le _ _ hp.2.2 hq.2.2)
  rw [dist_eq_norm]
  by_cases e : p-q = 0
  · simp [e]
  obtain ⟨hn,t⟩ := unit_direction e
  have b := bd (‖p-q‖⁻¹ • (p-q)).arg
  unfold F harmonic at b
  rw [normal_arg hn,← inner_sub_right,t,abs_of_nonneg (norm_nonneg _)] at b
  exact b

lemma region_body (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) : ∃ K : Body, (K : Set ℂ) = region μ ν ξ 0 := by
  obtain ⟨p,hp,_⟩ := (region_contact h k l j 0 zero_mem).1
  have c : IsClosed (region μ ν ξ 0) :=
    (strip_closed _ _).inter ((strip_closed _ _).inter (strip_closed _ _))
  have cp : IsCompact (region μ ν ξ 0) :=
    (isCompact_closedBall p 1).of_isClosed_subset c (fun _ hq => region_diameter hq hp)
  exact ⟨⟨_,(strip_convex _ _).inter ((strip_convex _ _).inter (strip_convex _ _)),
    cp,⟨p,hp⟩⟩,rfl⟩

lemma region_support (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) {z : ℝ} (e : (K : Set ℂ) = region μ ν ξ z) :
    ∀ x ∈ sector, angular K (x+z) = arcH μ x ∧
      angular K (x+z+π) = 1-arcH μ x := by
  intro x hx
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := region_contact h k l j z hx
  rw [← e] at hp hq
  have bd : ∀ t ∈ K, harmonic t (x+z) ∈ window μ x := by
    intro t ht
    have m : t ∈ region μ ν ξ z := e ▸ (show t ∈ (K : Set ℂ) from ht)
    exact mem_strip.mp m.1 _ hx
  unfold angular
  rw [normal_pi]
  constructor
  · rw [supp_eq (show q ∈ K from hq)]
    · exact eq
    · exact fun t ht => (bd t ht).2.trans_eq eq.symm
  · rw [supp_eq (show p ∈ K from hp),inner_neg_left,← harmonic,ep]; ring
    intro t ht
    rw [inner_neg_left,inner_neg_left,neg_le_neg_iff]
    exact ep.trans_le (bd t ht).1

def Realizes (K : Body) (μ ν ξ : Measure ℝ) :=
  UnitWidth K ∧ Nodes K ∧ EqOn (v μ) (f₀ K) sector ∧
    EqOn (v ν) (f₁ K) sector ∧ EqOn (v ξ) (f₂ K) sector

lemma arcH_zero (h : μ ≤ box L) : arcH μ 0 = 1/2 := by
  have r := (ray_diag h zero_mem).2
  rw [innerRay_zero,sin_zero,zero_mul,add_zero] at r
  linarith [H_harmonic zero_mem,H_zero]

theorem green_realization (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) : ∃ K : Body, Realizes K μ ν ξ := by
  obtain ⟨K,e⟩ := region_body h k l j
  have u := region_support h k l j e
  rw [region_cycle] at e
  have r := region_support k l h j.cycle e
  rw [region_cycle] at e
  have w := region_support l h k j.cycle.cycle e
  have per : Function.Periodic (angular K) (2*π) := by
    intro x
    rw [angular,angular,normal_period x]
  have s : ∀ x ∈ sector, angular K x = arcH μ x :=
    fun x hx => by simpa only [add_zero] using (u x hx).1
  have t : ∀ x ∈ sector, angular K (L+x) = 1-arcH ν x := by
    intro x hx
    rw [show L+x=x+(0-2*L)+π by unfold L; ring]
    exact (r x hx).2
  have y : ∀ x ∈ sector, angular K (2*L+x) = arcH ξ x := by
    intro x hx
    rw [show 2*L+x=x+(0-2*L-2*L)+2*π by unfold L; ring,per _]
    exact (w x hx).1
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · let P := fun x => angular K x + angular K (x+π) = 1
    have pp : Function.Periodic P π := by
      intro x
      unfold P
      rw [show x+π+π=x+2*π by ring,per x,add_comm (angular K (x+π))]
    have ps : ∀ x, P x := by
      apply three_normals pp
      · intro x hx
        unfold P
        rw [(u x hx).1,(u x hx).2]; ring
      · intro x hx
        unfold P
        rw [(r x hx).1,(r x hx).2]; ring
      · intro x hx
        unfold P
        rw [show x+(0+2*L)=x+(0-2*L-2*L)+2*π by unfold L; ring,per _,
          add_right_comm _ (2*π),per _,(w x hx).1,(w x hx).2]; ring
    intro z hz
    simpa only [P,angular,normal_pi,normal_arg hz] using ps z.arg
  · have a := t _ zero_mem
    have b := y _ zero_mem
    rw [add_zero,arcH_zero k] at a
    rw [add_zero,arcH_zero l] at b
    exact ⟨(s _ zero_mem).trans (arcH_zero h),by linarith,b⟩
  · intro x hx
    rw [f₀,s x hx,arcH,add_sub_cancel_left]
  · intro x hx
    rw [f₁,t x hx,add_comm L x,H_shift,arcH]; ring
  · intro x hx
    rw [f₂,y x hx,add_comm (2*L) x,H_period x,arcH,add_sub_cancel_left]

lemma potential_eq (h : μ ≤ box L) (k : ν ≤ box L) (e : EqOn (v μ) (v ν) sector) :
    W μ = W ν ∧ interaction μ = interaction ν := by
  have := cap_finite h
  have := cap_finite k
  constructor
  · rw [← integral_v h,← integral_v k]
    exact intervalIntegral.integral_congr (by rw [uIcc_of_le L_pos.le]; exact e)
  · calc
      interaction μ = ∫ x, v ν x ∂μ := integral_congr_ae ((ae_sector h).mono fun _ hx => e hx)
      _ = ∫ x, v μ x ∂ν := by
        unfold v
        rw [integral_integral_swap (f:=G) (integrable_G h k)]
        exact integral_congr_ae (ae_of_all _ fun y =>
          integral_congr_ae (ae_of_all _ fun x => G_comm x y))
      _ = interaction ν := integral_congr_ae ((ae_sector k).mono fun _ hx => e hx)

theorem Realizes.identities (r : Realizes K μ ν ξ) (h : μ ≤ box L) (k : ν ≤ box L)
    (l : ξ ≤ box L) : sectorMass K = M μ ν ξ ∧ loss K = Q μ ν ξ ∧
      excess K = M μ ν ξ - Q μ ν ξ ∧ linearDist K = D (v μ) (v ν) (v ξ) := by
  obtain ⟨a,b,c,_,i,j,m⟩ := green_representation r.1 r.2.1
  obtain ⟨a₁,a₂⟩ := potential_eq a h (i.trans r.2.2.1.symm)
  obtain ⟨b₁,b₂⟩ := potential_eq b k (j.trans r.2.2.2.1.symm)
  obtain ⟨c₁,c₂⟩ := potential_eq c l (m.trans r.2.2.2.2.symm)
  have d : sectorMass K = M μ ν ξ := by rw [sectorMass,M,M,a₁,b₁,c₁]
  have q : loss K = Q μ ν ξ := by rw [loss,Q,Q,a₂,b₂,c₂]
  refine ⟨d,q,by rw [← d,← q]; exact area_excess r.1 r.2.1,?_⟩
  unfold linearDist D
  congr 1
  ext e
  simp only [mem_ofPred_eq]
  obtain ⟨_,_,u,v,w⟩ := r
  constructor
  · rintro ⟨y,z,t,i,j,k⟩
    exact ⟨y,z,t,i.congr u.symm,j.congr v.symm,k.congr w.symm⟩
  · rintro ⟨y,z,t,i,j,k⟩
    exact ⟨y,z,t,i.congr u,j.congr v,k.congr w⟩

end Reuleaux
