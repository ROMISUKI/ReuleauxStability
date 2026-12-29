import Formalization.ReuleauxStability.StripValues
import Formalization.ReuleauxStability.FixedFit

/-! §6. The common-depth test and an explicit trial fit agree through
cubic order. On the short pieces the exact cap height supplies a
quadratic penalty for moving away from the endpoint. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory

def splitTrial (s : ℝ) := a s * capHeight s / (1+sin s)

variable {s x : ℝ}

lemma trial_eq (hs : s ∈ sector) :
    a s*capHeight s = splitTrial s*(1+sin s) :=
  (div_mul_cancel₀ _ (show 1+sin s ≠ 0 by linarith [sin_nonneg hs])).symm

lemma trial_bounds (hs : s ∈ sector) : 0 ≤ splitTrial s ∧ splitTrial s ≤ s^2/2 := by
  have u := capHeight_nonneg s
  have p : 0 < 1+sin s := by linarith [sin_nonneg hs]
  unfold splitTrial
  exact ⟨div_nonneg (mul_nonneg (a_bounds hs).1 u) p.le,(div_le_iff₀ p).mpr
    ((mul_le_of_le_one_left u (a_bounds hs).2).trans ((capHeight_bounds hs).2.trans
      (le_mul_of_one_le_right (by positivity) (by linarith [sin_nonneg hs]))))⟩

lemma trial_strip (hs : s ∈ sector) (hx : x ∈ sector) :
    |v (box s) x - sin x * splitTrial s| ≤ splitTrial s + 4*s^4 := by
  obtain ⟨p,b⟩ := trial_bounds hs
  have q := capHeight_nonneg s
  have r := trial_eq hs
  have u : 0 ≤ s^4 := by positivity
  apply abs_le.mpr
  constructor
  · linarith [v_nonneg (box_cap hs) hx,mul_le_of_le_one_left p (sin_le_one x)]
  rcases le_total s x with le|le
  · rw [box_after hs le]
    linarith [mul_le_mul_of_nonneg_right (a_anti hs hx le) q,
      mul_le_mul_of_nonneg_right (sin_mono hs hx le) p]
  · have h : s-x ∈ sector := ⟨by linarith,by linarith [hs.2,hx.1]⟩
    have t : a x - a s ≤ 2*(s-x) := by
      have l := (le_abs_self _).trans (abs_sin_sub_sin_le (L-x) (L-s))
      rw [show L-x-(L-s)=s-x by ring,abs_of_nonneg h.1] at l
      rw [a,a,← sub_div,div_le_iff₀ S_pos]
      linarith [mul_le_mul_of_nonneg_left S_lower.le h.1,h.1]
    have e : sin s - sin x ≤ s-x := by
      simpa only [abs_of_nonneg h.1] using (le_abs_self _).trans (abs_sin_sub_sin_le s x)
    rw [box_before' hs hx le]
    linarith only [r,u,(capHeight_bounds h).1,mul_le_mul_of_nonneg_right t q,
      mul_le_mul_of_nonneg_right e p,mul_le_mul_of_nonneg_left b h.1,
      mul_le_mul_of_nonneg_left (capHeight_bounds hs).2 h.1,sq_nonneg (s-x-3*s^2)]

theorem split_linear (hs : s ∈ sector) :
    splitTrial s ≤ linearDist (splitBody s) ∧
    linearDist (splitBody s) ≤ splitTrial s + 4*s^4 := by
  have h := box_cap hs
  have k := ends_cap (compensation hs).1.2
  have l := right_cap hs
  rw [((split_data hs).identities h k l).2.2.2]
  have e := common_depth (green_fit h k l) (v_nonneg k half_mem) hs
  rw [right_value hs.1,sub_sub_cancel,box_after hs le_rfl,trial_eq hs] at e
  have p := (trial_bounds hs).1
  refine ⟨le_of_mul_le_mul_left ?_ (show 0 < 2*(1+sin s) by linarith [sin_nonneg hs]),
    Fits.bound ⟨0,-(S*splitTrial s),S*splitTrial s,?_,?_,?_⟩⟩
  · linarith
  · intro x hx
    rw [show a x*0-b x*-(S*splitTrial s) = sin x * splitTrial s by rw [sin_b]; ring]
    exact trial_strip hs hx
  · intro x hx
    have vb := v_bound k hx
    have z := v_nonneg k hx
    have c := (mul_le_mul (by linarith [S_upper] : 1+S ≤ 2)
      (far_weight hs) (W_nonneg k) (by norm_num))
    have d : S*A x ≤ 1 := (A_cos x).trans_le (cos_le_one _)
    rw [show a x * -(S*splitTrial s) - b x * (S*splitTrial s) = -(S*A x*splitTrial s)
      by unfold A; ring,sub_neg_eq_add,abs_of_nonneg (add_nonneg z
        (mul_nonneg (mul_nonneg S_pos.le (A_nonneg hx)) p))]
    linarith [mul_le_of_le_one_left p d,show 0 ≤ s^4 by positivity]
  · intro x hx
    rw [right_value hs.1,show a x*(S*splitTrial s)-b x*0 = sin (L-x)*splitTrial s by
      rw [sin_b,b_flip]; ring]
    exact trial_strip hs (flip_mem hx)

theorem split_distance_estimate : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sector, s ≤ 1 →
    |d (splitBody s) - splitTrial s| ≤ C*s^4 := by
  obtain ⟨C,p,b⟩ := fixed_linearization
  refine ⟨16*C+4,by positivity,fun s hs le => ?_⟩
  have u := b _ (split_width s) (split_data hs).2.1
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (split_close hs le) 2) p.le
  obtain ⟨i,j⟩ := split_linear hs
  exact abs_le.mpr ⟨by linarith [(abs_le.mp u).1,show 0 ≤ s^4 by positivity],
    by linarith [(abs_le.mp u).2]⟩

end Reuleaux
