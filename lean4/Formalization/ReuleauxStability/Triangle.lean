import Formalization.ReuleauxStability.Regularity
import Formalization.ReuleauxStability.Sector
import Formalization.ReuleauxStability.Orbit

/-! The actual three-disk intersection and its support function. -/
noncomputable section
namespace Reuleaux
open Real Set Metric
open scoped RealInnerProductSpace

def vertex : ℂ := (-(√3)⁻¹ : ℝ) • normal (L/2)
def disks : Set ℂ := closedBall vertex 1 ∩ closedBall (vertex+1) 1 ∩
    closedBall (vertex+normal L) 1

lemma twoL : normal (2*L) = normal L - 1 := by
  rw [show 2*L = L+L by ring,normal_add]
  apply Complex.ext
  · simp [cos_L,show sin L = S from rfl]
    nlinarith [S_sq]
  · simp [cos_L]; ring

lemma equilateral :
    dist vertex (vertex+1) = 1 ∧ dist vertex (vertex+normal L) = 1 ∧
    dist (vertex+1) (vertex+normal L) = 1 := by
  have e := normal_norm (2*L)
  rw [twoL] at e
  simp [dist_eq_norm,norm_sub_rev (1:ℂ) (normal L),e]

lemma vertex_mem : vertex ∈ disks :=
  ⟨⟨mem_closedBall_self zero_le_one,equilateral.1.le⟩,equilateral.2.1.le⟩

def triangle : Body where
  carrier := disks
  convex' := ((convex_closedBall _ _).inter (convex_closedBall _ _)).inter (convex_closedBall _ _)
  isCompact' := ((isCompact_closedBall _ _).inter_right isClosed_closedBall).inter_right
    isClosed_closedBall
  nonempty' := ⟨_,vertex_mem⟩

def H := angular triangle
def d := orbitDist triangle

lemma normal_sector (x : ℝ) : normal x = a x • (1:ℂ) + b x • normal L := by
  apply Complex.ext
  · simp [cos_L,cos_a x]; ring
  · simp [show sin L = S from rfl,sin_b x,mul_comm]

lemma normal_distance {x y : ℝ} (h : cos (y-x) ≥ 1/2) :
    dist (normal x) (normal y) ≤ 1 := by
  rw [dist_eq_norm]
  have e := norm_sub_sq_real (normal x) (normal y)
  rw [normal_norm,normal_norm,normal_dot] at e
  nlinarith

lemma arc_mem {x : ℝ} (hx : x ∈ sector) : vertex + normal x ∈ triangle := by
  have co : ∀ t ∈ sector, 1/2 ≤ cos t :=
    fun _ ht => cos_L ▸ cos_le_cos_of_nonneg_of_le_pi ht.1
      (by linarith [L_half_pi,pi_pos]) ht.2
  have e := normal_distance (x:=0) (y:=x) (by simpa using co x hx)
  rw [normal_zero,dist_comm] at e
  have e' := normal_distance (x:=x) (y:=L) (co _ (flip_mem hx))
  change vertex + normal x ∈ disks
  simp only [disks,mem_inter_iff,mem_closedBall,dist_add_left]
  exact ⟨⟨by simp [dist_eq_norm],e⟩,e'⟩

lemma disk_support {u p y : ℂ} (hu : ‖u‖ = 1) (hy : dist y p ≤ 1) :
    ⟪u,y⟫ ≤ ⟪u,p⟫ + 1 := by
  have e := real_inner_le_norm u (y-p)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm] at e
  linarith

lemma vertex_lower {u y : ℂ} (hu : ‖u‖ = 1) (hy : dist y (vertex+u) ≤ 1) :
    ⟪u,vertex⟫ ≤ ⟪u,y⟫ := by
  have e := disk_support (u := -u) (by rwa [norm_neg]) hy
  rw [inner_neg_left,inner_neg_left,inner_add_right,real_inner_self_eq_norm_sq,hu] at e
  linarith

theorem H_sector {x : ℝ} (hx : x ∈ sector) :
    H x = 1 - cos (x-L/2)/√3 ∧ H (x+π) = cos (x-L/2)/√3 := by
  have e : ⟪normal x,vertex⟫ = -cos (x-L/2)/√3 := by
    rw [vertex,real_inner_smul_right,normal_dot,← cos_neg (L/2-x),neg_sub]
    ring
  unfold H angular
  constructor
  · rw [supp_eq (arc_mem hx),inner_add_right,real_inner_self_eq_norm_sq,normal_norm,e]
    · ring
    · intro y hy
      rw [inner_add_right,real_inner_self_eq_norm_sq,normal_norm,one_pow]
      exact disk_support (normal_norm x) hy.1.1
  · rw [normal_pi, supp_eq (show vertex ∈ triangle from vertex_mem),inner_neg_left,e]
    · ring
    · intro y hy
      rw [inner_neg_left,inner_neg_left,neg_le_neg_iff,normal_sector x,
        inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_left]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (vertex_lower (u:=1) norm_one hy.1.2) (a_bounds hx).1)
        (mul_le_mul_of_nonneg_left (vertex_lower (normal_norm L) hy.2) (b_bounds hx).1)

lemma vertex_rotate : normal (2*L)*vertex = vertex + 1 := by
  rw [vertex, mul_smul_comm,← normal_add, show 2*L + L/2 = π - L/2 by unfold L; ring]
  apply Complex.ext
  · simp [cos_half,S_eq,cos_pi_sub]
    have p : 0 < √3 := by positivity
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · simp [sin_pi_sub]

lemma rotate_mem {z : ℂ} : normal (2*L) * z ∈ triangle ↔ z ∈ triangle := by
  have e : ∀ a : ℂ, dist (normal (2*L) * z) (normal (2*L)*a) = dist z a := by
    intro a
    rw [dist_eq_norm,← mul_sub,norm_mul,normal_norm,one_mul,dist_eq_norm]
  have e₀ := e vertex
  have e₁ := e (vertex+1)
  have e₂ := e (vertex+normal L)
  rw [vertex_rotate] at e₀
  rw [mul_add,vertex_rotate,mul_one,show vertex + 1 + normal (2*L) = vertex + normal L
    by rw [twoL]; abel] at e₁
  rw [mul_add,vertex_rotate,← normal_add,show 2*L+L = π by unfold L; ring,
      show normal π = -1 from Complex.exp_pi_mul_I,add_neg_cancel_right] at e₂
  change normal (2*L)*z ∈ disks ↔ z ∈ disks
  simp only [disks,mem_inter_iff,mem_closedBall,e₀,e₁,e₂]
  tauto

lemma H_period : Function.Periodic H (2*L) := by
  intro x
  have ip : ∀ z : ℂ, ⟪normal (x+2*L),normal (2*L)*z⟫ = ⟪normal x,z⟫ := by
    intro z
    rw [normal_add,mul_comm (normal x),Complex.inner,Complex.inner,map_mul]
    have e : normal (2*L) * starRingEnd ℂ (normal (2*L)) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,normal_norm]
      norm_num
    rw [show normal (2*L)*z * (starRingEnd ℂ (normal (2*L))*starRingEnd ℂ (normal x)) =
      normal (2*L)*starRingEnd ℂ (normal (2*L)) * (z*starRingEnd ℂ (normal x)) by
        ring, e, one_mul]
  unfold H angular
  apply le_antisymm
  · apply supp_le
    intro y hy
    have hn : normal (2*L) ≠ 0 := norm_pos_iff.mp (by rw [normal_norm]; norm_num)
    obtain ⟨z,rfl⟩ : ∃ z, normal (2*L)*z = y := ⟨y/normal (2*L),mul_div_cancel₀ _ hn⟩
    rw [ip]
    exact inner_le_supp (rotate_mem.mp hy) _
  · apply supp_le
    intro z hz
    rw [← ip]
    exact inner_le_supp (rotate_mem.mpr hz) _

theorem triangle_width : UnitWidth triangle := by
  let F := fun x => H x + H (x+π)
  have period : Function.Periodic F L := by
    intro x
    change H (x+L) + H (x+L+π) = H x + H (x+π)
    have e : H (x+π) = H (x+L) := by
      rw [show x+π=x+L+2*L by unfold L; ring,H_period (x+L)]
    rw [e,show x+L+π=x+2*L+2*L by unfold L; ring,H_period (x+2*L),H_period x,add_comm]
  intro u hu
  have w : F u.arg = 1 := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico L_pos u.arg 0
    rw [zero_add] at hn
    rw [← period.sub_zsmul_eq n]
    obtain ⟨e,f⟩ := H_sector (Ico_subset_Icc_self hn)
    unfold F
    rw [e,f]; ring
  simpa only [F,H,angular,normal_pi,normal_arg hu] using w

lemma H_shift (x : ℝ) : H (x+L) = 1-H x := by
  have h : H (x+π) = 1-H x := triangle_width.angular_pi x
  rwa [show x+π=x+L+2*L by unfold L; ring,H_period (x+L)] at h

lemma H_zero : H 0 = 1/2 := by
  rw [(H_sector zero_mem).1,zero_sub,cos_neg,cos_half,S_eq]
  have : 0 < √3 := by positivity
  field_simp
  ring

theorem d_min (K : Body) : ∃ g : Motion, d K = hausdorffDist (K : Set ℂ) (g '' disks) :=
  orbit_min triangle K

end Reuleaux
