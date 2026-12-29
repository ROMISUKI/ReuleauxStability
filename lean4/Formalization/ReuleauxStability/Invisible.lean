import Formalization.ReuleauxStability.ExtraLimits

/-! §6. A middle interval of length `c*s^3` in the opposite sector.
It survives in the area at cubic order but affects the optimal
distance only at fourth order. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

def middleSize (c s : ℝ) := c*s^3/2
def invisibleBody (c : ℝ) := extension box (middleSize c)
def invisibleCost (c : ℝ) := c*w (L/2)
def third (c s : ℝ) := oppositeStrips (box s) (middleSize c s)

variable {c s x z : ℝ}

lemma invisibleCost_pos (p : 0 < c) : 0 < invisibleCost c :=
  mul_pos p (w_pos ⟨half_pos L_pos,by linarith [L_pos]⟩)

lemma middle_size (p : 0 < c) : Tendsto (middleSize c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,split_range.mono fun _ h => half_pos (mul_pos p (pow_pos h.1 3))⟩
  change Tendsto (fun s => c*s^3/2) (𝓝[>] 0) (𝓝 0)
  simpa using ((right_zero.pow 3).const_mul c).div_const 2

lemma middle_limit (p : 0 < c) {f : ℝ → ℝ} (l : Continuous f) :
    Tendsto (fun s => (∫ x, f x ∂middle (middleSize c s))/s^3) (𝓝[>] 0) (𝓝 (c*f (L/2))) := by
  have t := ((band_limit l (L/2)).comp (middle_size p)).const_mul (c/2)
  rw [show c/2*(2*f (L/2)) = c*f (L/2) by ring] at t
  apply t.congr'
  filter_upwards [split_range] with s h
  have q := h.1
  simp only [Function.comp_apply,middleSize,middle]
  field_simp

lemma invisible_need (p : 0 < c) :
    Tendsto (fun s => need (box s) (middleSize c s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
  simpa only [need,sub_div,sub_zero] using
    base_closure_limit.sub (cubic_to_square (middle_limit p continuous_a))

lemma invisible_data (p : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ExtraData (box s) (middleSize c s) s :=
  extra_data (split_range.mono fun _ h => ⟨box_cap h.2.1,(half_pos (mul_pos p (pow_pos h.1 3))).le⟩)
    (tendsto_nhds_of_tendsto_nhdsWithin (middle_size p)) (invisible_need p)

lemma third_limit (p : 0 < c) :
    Tendsto (fun s => W (third c s)/s^3) (𝓝[>] 0) (𝓝 (invisibleCost c)) :=
  opposite_limit (invisible_data p) (middle_limit p continuous_w)

lemma invisible_family (p : 0 < c) : ExtraFamily box (middleSize c) (invisibleCost c) := by
  refine ⟨invisible_data p,Eventually.of_forall fun _ => le_rfl,(third_limit p).congr' ?_⟩
  filter_upwards [invisible_data p] with s h
  rw [extension,h.total,add_sub_cancel_left]
  rfl

theorem invisible_compensation (p : 0 < c) :
    Tendsto (fun s => balanceLength (need (box s) (middleSize c s))/s^2)
      (𝓝[>] 0) (𝓝 kappa) := by
  have t := (invisible_need p).sub ((right_zero.pow 2).const_mul 2)
  norm_num at t
  apply t.squeeze' (invisible_need p)
  · filter_upwards [invisible_data p,split_range] with s h u
    have a := half_sector h.inside
    have b := h.length
    rw [sub_le_comm,← sub_div,div_le_iff₀ (pow_pos u.1 2)]
    linarith only [b.2,box_weight_le a,pow_le_pow_left₀ a.1 b.1.2 2]
  filter_upwards [invisible_data p] with s h
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (W_nonneg
    (box_cap (half_sector h.inside)))).trans_eq h.length.2) (sq_nonneg _)

lemma adjusted_strip (hs : s ∈ sector) (hx : x ∈ sector) (p : 0 ≤ z) (q : z ≤ splitTrial s) :
    |v (box s) x-sin x*(splitTrial s-z)| ≤ splitTrial s+4*s^4+s*z := by
  have b := mul_nonneg hs.1 p
  have u : 0 ≤ s^4 := by positivity
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [v_nonneg (box_cap hs) hx,mul_le_of_le_one_left (sub_nonneg.mpr q)
      (sin_le_one x),p,u,b]
  rcases le_total x s with l|l
  · linarith only [(abs_le.mp (trial_strip hs hx)).2,mul_le_mul_of_nonneg_right
      ((sin_le hx.1).trans l) p]
  rw [box_after hs l]
  linarith only [trial_eq hs,u,mul_le_mul_of_nonneg_right (a_anti hs hx l) (capHeight_nonneg s),
    mul_le_mul_of_nonneg_right (sin_mono hs hx l) (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_right (sin_le hs.1) p]

lemma adjusted_linear (h : ExtraData (box s) z s) (hs : s ∈ sector)
    (q : 2*W (oppositeStrips (box s) z) ≤ splitTrial s) :
    linearDist (extendedBody (box s) z) ≤ splitTrial s+4*s^4+s*(2*W (oppositeStrips (box s) z)) := by
  let y := 2*W (oppositeStrips (box s) z)
  let D₀ := splitTrial s-y
  have p : 0 ≤ y := mul_nonneg (by norm_num) (W_nonneg h.other)
  have g : 0 ≤ D₀ := sub_nonneg.mpr q
  rw [(h.realizes.identities h.cap h.other (rev_cap h.cap)).2.2.2]
  refine Fits.bound ⟨0,-(S*D₀),S*D₀,?_,?_,?_⟩
  · intro x hx
    rw [show a x*0-b x*-(S*D₀) = sin x*D₀ by rw [sin_b]; ring]
    exact adjusted_strip hs hx p q
  · intro x hx
    have u := v_nonneg h.other hx
    have i : v (oppositeStrips (box s) z) x ≤ y := (v_bound h.other hx).trans
      (mul_le_mul_of_nonneg_right (by linarith [S_upper]) (W_nonneg h.other))
    have j := mul_le_of_le_one_left g ((A_cos x).trans_le (cos_le_one _))
    rw [show a x * -(S*D₀) - b x * (S*D₀) = -(S*A x*D₀) by unfold A; ring,
      sub_neg_eq_add,abs_of_nonneg (add_nonneg u (mul_nonneg (mul_nonneg S_pos.le (A_nonneg hx)) g))]
    change _ ≤ splitTrial s + 4*s^4 + s*y
    have e : D₀+y = splitTrial s := sub_add_cancel ..
    linarith only [i,j,e,mul_nonneg hs.1 p,show 0 ≤ s^4 by positivity]
  · intro x hx
    rw [rev_v,show a x*(S*D₀)-b x*0 = sin (L-x)*D₀ by rw [sin_b,b_flip]; ring]
    exact adjusted_strip hs (flip_mem hx) p q

theorem invisible_distance (p : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    |d (invisibleBody c s)-(s^2/2-(1+kappa)*s^3/2)| ≤ C*s^4 := by
  obtain ⟨B,u,l⟩ := fixed_linearization
  have r := invisibleCost_pos p
  have w := (cubic_to_square (third_limit p)).const_mul 2
  rw [mul_zero] at w
  refine ⟨16*B+8+2*(invisibleCost c+1),by positivity,?_⟩
  filter_upwards [split_range,invisible_data p,w.eventually_lt trial_limit (by norm_num),
    (third_limit p).eventually (Iio_mem_nhds (lt_add_one (invisibleCost c))),
    (invisible_family p).mass_limit.eventually (Iio_mem_nhds
      (show kappa < 2 by linarith [kappa_le]))] with s q h a b e
  have y := q.1
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (pow_pos y 2)] at a
  rw [div_lt_iff₀ (pow_pos y 3)] at b
  rw [div_lt_iff₀ (pow_pos y 2)] at e
  have n := h.realizes
  have v : dist (invisibleBody c s) triangle ≤ 4*s^2 := (matched_dist_bound n.1 n.2.1).trans
    ((mul_le_mul (by linarith [S_upper] : 1+S ≤ 2) e.le (sectorMass_nonneg n.1)
      (by norm_num)).trans_eq (by ring))
  have m := (l _ n.1 n.2.1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg v 2) u.le)
  have j := adjusted_linear h q.2.1 a.le
  have k := h.linear q.2.1 le_rfl
  have o := mul_le_mul_of_nonneg_left b.le y.le
  unfold invisibleBody extension third at *
  obtain ⟨i₁,i₂⟩ := abs_le.mp (trial_taylor q.2.1 q.2.2)
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp m).1,k,i₁,mul_nonneg r.le (show 0 ≤ s^4 by positivity),
      show 0 ≤ s^4 by positivity]
  linarith only [(abs_le.mp m).2,j,o,i₂]

end Reuleaux
