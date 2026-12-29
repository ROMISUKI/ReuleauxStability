import Formalization.ReuleauxStability.Excess

/-! Blaschke–Lebesgue with its full equality statement. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set

variable {K T : Body} {r : ℝ}

lemma d_nonneg (K : Body) : 0 ≤ d K := by
  obtain ⟨g,e⟩ := orbit_min triangle K
  exact dist_nonneg.trans_eq e.symm

lemma d_le_dist (K : Body) : d K ≤ dist K triangle := by
  simpa only [d,moved_refl] using orbit_le triangle K (IsometryEquiv.refl ℂ)

theorem d_zero_iff (K : Body) : d K = 0 ↔ ∃ g : Motion, K = moved triangle g := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := orbit_min triangle K
    exact ⟨g,dist_eq_zero.mp (e.symm.trans h)⟩
  · rintro ⟨g,e⟩
    exact le_antisymm ((orbit_le _ _ g).trans (dist_eq_zero.mpr e).le) (d_nonneg K)

lemma three_sectors {P : ℝ → Prop} (p : Function.Periodic P π)
    (u : ∀ x ∈ sector, P x) (v : ∀ x ∈ sector, P (L+x)) (w : ∀ x ∈ sector, P (2*L+x)) :
    ∀ x, P x := by
  intro x
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x 0
  rw [zero_add] at hm
  rw [← p.sub_zsmul_eq m]
  generalize x - m • π = z at *
  rcases le_total z L with l|l
  · exact u z ⟨hm.1,l⟩
  rcases le_total z (2*L) with q|q
  · simpa using v (z-L) ⟨by linarith,by linarith⟩
  · have : π = 3*L := by unfold L; ring
    simpa using w (z-2*L) ⟨by linarith,by linarith [hm.2]⟩

lemma three_dist (h : UnitWidth K) (k : UnitWidth T) (hr : 0 ≤ r)
    (u : ∀ x ∈ sector, |angular K x - angular T x| ≤ r)
    (v : ∀ x ∈ sector, |angular K (L+x) - angular T (L+x)| ≤ r)
    (w : ∀ x ∈ sector, |angular K (2*L+x) - angular T (2*L+x)| ≤ r) : dist K T ≤ r := by
  rw [hausdorff_angular _ _ hr]
  refine three_sectors (P:=fun x => |angular K x-angular T x| ≤ r) ?_ u v w
  intro x
  dsimp only
  rw [h.angular_pi,k.angular_pi,sub_sub_sub_cancel_left,abs_sub_comm]

def sectorMass (K : Body) := M (μ₀ K) (μ₁ K) (μ₂ K)
def loss (K : Body) := Q (μ₀ K) (μ₁ K) (μ₂ K)

lemma sectorMass_nonneg (h : UnitWidth K) : 0 ≤ sectorMass K :=
  add_nonneg (add_nonneg (W_nonneg h.defect_cap) (W_nonneg (h.rotate _).defect_cap))
    (W_nonneg (h.rotate _).defect_cap)

theorem matched_dist_bound (h : UnitWidth K) (n : Nodes K) :
    dist K triangle ≤ (1+S)*sectorMass K := by
  obtain ⟨a,b,c,_,i,j,k⟩ := green_representation h n
  have u := W_nonneg a
  have t := W_nonneg b
  have s := W_nonneg c
  have le : ∀ μ, μ ≤ box L → W μ ≤ sectorMass K → ∀ x ∈ sector,
      |v μ x| ≤ (1+S)*sectorMass K := by
    intro μ cap l x hx
    rw [abs_of_nonneg (v_nonneg cap hx)]
    exact (v_bound cap hx).trans (mul_le_mul_of_nonneg_left l (by linarith [S_pos]))
  have q := sectorMass_nonneg h
  have p := S_pos
  apply three_dist h triangle_width (by positivity)
  · intro x hx
    rw [← show v (μ₀ K) x = angular K x - angular triangle x from i hx]
    exact le _ a (by unfold sectorMass M; linarith) x hx
  · intro x hx
    rw [← abs_neg,← show v (μ₁ K) x = -(angular K (L+x)-angular triangle (L+x)) from j hx]
    exact le _ b (by unfold sectorMass M; linarith) x hx
  · intro x hx
    rw [← show v (μ₂ K) x = angular K (2*L+x) - angular triangle (2*L+x) from k hx]
    exact le _ c (by unfold sectorMass M; linarith) x hx

lemma triangle_nodes : Nodes triangle := by
  have l := H_shift 0
  have e := H_period 0
  rw [zero_add,H_zero] at l e
  exact ⟨H_zero,show H L = 1/2 by linarith,e⟩

theorem triangle_area : volume.real (triangle : Set ℂ) = (π-√3)/2 := by
  have le := actual_mass_bound triangle_width triangle_nodes
  rw [dist_self,mul_zero] at le
  obtain ⟨a,b,c,j,_⟩ := green_representation triangle_width triangle_nodes
  have eq := area_excess triangle_width triangle_nodes
  unfold excess at eq
  linarith [(green_equality a b c j).1,(Q_uniform a b c).1]

lemma full_v {x : ℝ} (hx : x ∈ sector) : v (box L) x = w x := by
  rw [v,box,← intervalIntegral.integral_of_le L_pos.le]
  simp_rw [G_comm x]
  exact G_integral hx

lemma matched_full (h : UnitWidth K) (n : Nodes K)
    (u : μ₀ K = box L) (v' : μ₁ K = box L) (w' : μ₂ K = box L) :
    K = rotateBody triangle L := by
  obtain ⟨_,_,_,_,i,j,k⟩ := green_representation h n
  rw [u] at i
  rw [v'] at j
  rw [w'] at k
  have e : ∀ x, angular (rotateBody triangle L) x = 1-H x :=
    fun x => (angular_rotate _ _ _).trans (H_shift x)
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply three_dist h (triangle_width.rotate L) le_rfl
  · intro x hx
    have q := i hx
    rw [f₀,full_v hx,w,H_weight hx] at q
    rw [e,H_weight hx,abs_nonpos_iff]
    linarith
  · intro x hx
    have q := j hx
    rw [f₁,full_v hx,w,add_comm L x,H_shift,H_weight hx] at q
    rw [e,add_comm L x,H_shift,H_weight hx,abs_nonpos_iff]
    linarith
  · intro x hx
    have q := k hx
    rw [f₂,full_v hx,w,add_comm (2*L) x,H_period x,H_weight hx] at q
    rw [e,add_comm (2*L) x,H_period x,H_weight hx,abs_nonpos_iff]
    linarith

theorem blaschke_lebesgue (h : UnitWidth K) :
    0 ≤ excess K ∧ (excess K = 0 ↔ d K = 0) := by
  obtain ⟨g,n⟩ := matching h
  have hg := h.move g
  obtain ⟨a,b,c,j,_⟩ := green_representation hg n
  obtain ⟨le,eq⟩ := green_equality a b c j
  have E := area_excess hg n
  rw [moved_excess] at E
  refine ⟨le.trans_eq E.symm,fun he => ?_,fun hd => ?_⟩
  · have inv : d (moved K g) = d K := orbit_invariant K triangle g
    rw [← inv]
    rcases eq.mp (E.symm.trans he) with ⟨u,v,w⟩|⟨u,v,w⟩
    · have bd := matched_dist_bound hg n
      simp [sectorMass,M,u,v,w,W] at bd
      exact (d_zero_iff _).mpr ⟨IsometryEquiv.refl ℂ,by rwa [moved_refl]⟩
    · exact (d_zero_iff _).mpr ⟨place L 0,matched_full hg n u v w⟩
  · obtain ⟨r,hr⟩ := (d_zero_iff K).mp hd
    rw [hr,moved_excess,excess,triangle_area,sub_self]

theorem area_minimum (h : UnitWidth K) :
    (π-√3)/2 ≤ volume.real (K : Set ℂ) ∧
    (volume.real (K : Set ℂ) = (π-√3)/2 ↔ ∃ g : Motion, (K : Set ℂ) = g '' disks) := by
  obtain ⟨le,eq⟩ := blaschke_lebesgue h
  rw [d_zero_iff,excess,sub_eq_zero] at eq
  exact ⟨sub_nonneg.mp le,eq.trans (exists_congr fun _ => ⟨fun e => congrArg
    (fun U : Body => (U : Set ℂ)) e,fun e => ConvexBody.ext e⟩)⟩

end Reuleaux
