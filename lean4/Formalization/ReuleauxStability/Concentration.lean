import Formalization.ReuleauxStability.Gain
import Formalization.ReuleauxStability.Tests

/-! Theorem 3.1 on signed sectors. All estimates are uniform up to the
two ends of each chart of the circle of unoriented normals. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {μ ν ξ : Measure ℝ} {z y η : ℝ}

lemma depth_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (hη : η ∈ sector) (q : z ≤ η/2) (r : L-y ≤ η/2) :
    η*fitGap μ ν ξ ≤ 2*(dev μ z + dev ξ y) + η*E ν + 3*η^2*total μ ν ξ := by
  have u := node_left h hη q
  have v := node_right l hη r
  have d := common_depth (green_fit h k l) (v_nonneg k half_mem) hη
  have le := green_bound h k l
  rw [← total_eq] at le
  have t : 0 ≤ total μ ν ξ := add_nonneg (add_nonneg (E_nn h) (E_nn k)) (E_nn l)
  have b : sin η*D (Reuleaux.v μ) (Reuleaux.v ν) (Reuleaux.v ξ) ≤ η*total μ ν ξ :=
    (mul_le_mul_of_nonneg_left le (sin_nonneg hη)).trans (mul_le_mul_of_nonneg_right
      (sin_le hη.1) t)
  have m := mul_le_mul_of_nonneg_left d hη.1
  have n := mul_le_mul_of_nonneg_left b hη.1
  unfold fitGap total at *
  linarith only [u,v,m,n,mul_nonneg (sq_nonneg η) (E_nn k)]

lemma interior_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (hz : z ∈ sector) (p : 0 < η) (q : η/2 ≤ z) (r : η/2 ≤ L-z) :
    η*(E μ-D (v μ) (v ν) (v ξ)) ≤ 8*dev μ z := by
  rcases le_total (E μ) (D (v μ) (v ν) (v ξ)) with le|le
  · exact (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr le)).trans
      (mul_nonneg (by norm_num) (dev_nn h z))
  linarith only [interior_value h p q r,mul_le_mul_of_nonneg_left (local_test h k l hz) p.le,
    mul_nonneg (mul_nonneg p.le (A_nonneg hz)) (sub_nonneg.mpr le)]

lemma chart_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (hz : z ∈ sector) (p : 0 < η) (b : η ≤ L) :
    η*fitGap μ ν ξ ≤ 8*walk μ ν ξ z + 3*η^2*total μ ν ξ := by
  have u := dev_nn h z
  have m := dev_nn k 0
  have n := dev_nn l L
  have j := mul_nonneg (flip_mem hz).1 (E_nn k)
  have i := mul_nonneg hz.1 (E_nn l)
  unfold walk
  rcases le_total z (η/2) with q|q
  · have w := depth_bound h k l ⟨p.le,b⟩ q (show L-L ≤ η/2 by linarith)
    linarith only [u,m,n,j,i,w,
      mul_le_mul_of_nonneg_right (show η/2 ≤ L-z by linarith) (E_nn k)]
  rcases le_total (L-z) (η/2) with r|r
  · have w := depth_bound k l h ⟨p.le,b⟩ (show 0 ≤ η/2 by linarith) r
    rw [gap_cycle,total_rotate] at w
    linarith only [u,m,n,j,i,w,mul_le_mul_of_nonneg_right q (E_nn l)]
  have t : 0 ≤ total μ ν ξ := add_nonneg (add_nonneg (E_nn h) (E_nn k)) (E_nn l)
  unfold fitGap total at *
  linarith only [interior_bound h k l hz p q r,m,n,j,i,
    mul_le_mul_of_nonneg_right q (E_nn l),mul_le_mul_of_nonneg_right r (E_nn k),
    mul_nonneg (sq_nonneg η) t]

lemma centre_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (p : 0 < η) (b : η ≤ L) :
    η*fitGap μ ν ξ ≤ 16*chartMin μ ν ξ + 3*η^2*total μ ν ξ := by
  obtain ⟨z,hz,e,_⟩ := chart_min h k l
  linarith only [chart_bound h k l hz p b,(cost_walk h k l hz).2,e]

theorem concentration_sufficient (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (p : 0 < η) (b : η ≤ L) :
    η*fitGap μ ν ξ ≤ 16*leastCost μ ν ξ + 3*η^2*total μ ν ξ := by
  have u := centre_bound k l h p b
  have v := centre_bound l h k p b
  rw [gap_cycle,total_rotate] at u
  rw [← gap_cycle ξ μ ν,← total_rotate ξ μ ν] at v
  unfold leastCost
  rcases min_choice (chartMin μ ν ξ) (min (chartMin ν ξ μ) (chartMin ξ μ ν)) with e|e
  · rw [e]; exact centre_bound h k l p b
  rw [e]
  rcases min_choice (chartMin ν ξ μ) (chartMin ξ μ ν) with f|f
  · rw [f]; exact u
  · rw [f]; exact v

theorem fit_concentration {ι : Type*} {F : Filter ι} {u v w : ι → Measure ℝ}
    (h : ∀ᶠ i in F, u i ≤ box L ∧ v i ≤ box L ∧ w i ≤ box L ∧ 0 < total (u i) (v i) (w i)) :
    Tendsto (fun i => fitGap (u i) (v i) (w i)/total (u i) (v i) (w i)) F (𝓝 0) ↔
    Tendsto (fun i => spread (u i) (v i) (w i)) F (𝓝 0) := by
  constructor
  · intro t
    have b := (tendsto_const_nhds (x:=(44:ℝ))).mul t
    rw [mul_zero] at b
    apply tendsto_const_nhds.squeeze' b
    · exact h.mono fun _ ⟨a,b,c,d⟩ => div_nonneg (least_nn a b c) d.le
    · filter_upwards [h] with i hi
      obtain ⟨a,b,c,d⟩ := hi
      dsimp only [spread]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (concentration_necessary a b c d) d.le
  intro t
  apply tendsto_order.mpr
  refine ⟨fun r hr => h.mono fun _ ⟨a,b,c,d⟩ => hr.trans_le
    (div_nonneg (gap_nn a b c) d.le),fun r hr => ?_⟩
  let η := min L (r/6)
  have p : 0 < η := lt_min L_pos (by linarith)
  have q : η ≤ r/6 := min_le_right ..
  filter_upwards [h,t.eventually (Iio_mem_nhds (show 0 < η*r/32 by positivity))] with i hi ht
  obtain ⟨a,b,c,d⟩ := hi
  have m := concentration_sufficient a b c p (min_le_left _ _)
  have l := (div_lt_iff₀ d).mp (show spread (u i) (v i) (w i) < η*r/32 from ht)
  rw [div_lt_iff₀ d]
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [l,m,mul_le_mul_of_nonneg_right q (mul_nonneg p.le d.le)]

end Reuleaux
