import Formalization.ReuleauxStability.Spread

/-! Lower tests for the fit of concentrated data (§3). -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter

variable {μ ν ξ : Measure ℝ} {x z s η : ℝ}

lemma residual_near_left (hs : s ∈ innerSector) (hx : x ≤ s) (p : 0 < η) (q : η/2 ≤ x) :
    η*(1-residual s x) ≤ 8*|x-s| := by
  have m : s/2 ∈ sector := ⟨by linarith [hs.1],by linarith [hs.1,hs.2]⟩
  have b : η/8 ≤ sin (s/2) := by linarith [sin_lower m]
  have d := (le_abs_self _).trans (abs_sin_sub_sin_le (s/2) (x-s/2))
  rw [show s/2-(x-s/2)=s-x by ring,abs_sub_comm] at d
  rw [residual_left hs hx]
  apply le_of_mul_le_mul_right _ (show 0 < sin (s/2) by linarith)
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (by linarith : sin (s/2) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left d p.le,
    mul_le_mul_of_nonneg_left b (abs_nonneg (x-s))]

lemma residual_near (hs : s ∈ innerSector) (p : 0 < η) (q : η/2 ≤ z) (r : η/2 ≤ L-z) :
    η*((1+A z)*wt s-G z s) ≤ 8*(|z-s| * wt s) := by
  have a : η*(1-residual s z) ≤ 8*|z-s| := by
    rcases le_total z s with le|le
    · exact residual_near_left hs le p q
    · have b := residual_near_left (flip_inner hs) (sub_le_sub_left le L) p r
      rwa [residual_flip,show L-z-(L-s)=s-z by ring,abs_sub_comm] at b
  have e := mul_le_mul_of_nonneg_right a (wt_nn (Ioo_subset_Icc_self hs))
  have ne : wt s ≠ 0 := (mul_pos S_pos (w_pos hs)).ne'
  rw [residual,U,← wt,mul_assoc,sub_mul,sub_mul,div_mul_cancel₀ _ ne] at e
  linarith

lemma interior_value (h : μ ≤ box L) (p : 0 < η) (q : η/2 ≤ z) (r : η/2 ≤ L-z) :
    η*((1+A z)*E μ-v μ z) ≤ 8*dev μ z := by
  have i := (integrable_sector h continuous_wt).const_mul (1+A z)
  have j : Integrable (G z) μ := integrable_sector h (by unfold G; fun_prop)
  rw [E_integral,v,dev,← integral_const_mul,← integral_sub i j,← integral_const_mul,
    ← integral_const_mul]
  apply integral_mono_ae ((i.sub j).const_mul _) (integrable_sector h (by fun_prop))
  exact (ae_inner h).mono fun _ hs => residual_near hs p q r

lemma node_kernel (hs : s ∈ sector) (hη : η ∈ sector) {d : ℝ}
    (hd : 0 ≤ d) (l : s-η/2 ≤ d) :
    η*(2*(1-2*η)*wt s-G η s) ≤ 4*(d*wt s) := by
  have w := wt_nn hs
  rcases le_total s η with t|t
  · have e : 2*wt s ≤ sin s := by
      rw [wt,Reuleaux.w,A_formula]
      have r : S*(sin s/(2*S)) = sin s/2 := by have := S_pos; field_simp
      linarith [mul_le_of_le_one_right S_pos.le (cos_le_one s)]
    rw [G_right t]
    have b : 2*(1-2*η)*wt s ≤ sin s*a η := by
      linarith only [mul_le_mul_of_nonneg_right e (a_bounds hη).1,
        mul_le_mul_of_nonneg_right (a_drop hη).2 w]
    exact (mul_nonpos_of_nonneg_of_nonpos hη.1 (sub_nonpos.mpr b)).trans
      (by positivity)
  · linarith only [mul_nonneg hη.1 (G_nonneg hη hs),mul_nonneg (sq_nonneg η) w,
      mul_le_mul_of_nonneg_right (show η ≤ 2*d by linarith) w]

lemma node_integral (h : μ ≤ box L) (z x : ℝ)
    (b : ∀ s ∈ sector, η*(2*(1-2*η)*wt s-G x s) ≤ 4*(|z-s| * wt s)) :
    η*(2*(1-2*η)*E μ-v μ x) ≤ 4*dev μ z := by
  have i := (integrable_sector h continuous_wt).const_mul (2*(1-2*η))
  have j : Integrable (G x) μ := integrable_sector h (by unfold G; fun_prop)
  rw [E_integral,v,dev,← integral_const_mul,← integral_sub i j,← integral_const_mul,
    ← integral_const_mul]
  apply integral_mono_ae ((i.sub j).const_mul _) (integrable_sector h (by fun_prop))
  exact (ae_sector h).mono b

lemma node_left (h : μ ≤ box L) (hη : η ∈ sector) (q : z ≤ η/2) :
    η*(2*(1-2*η)*E μ-v μ η) ≤ 4*dev μ z :=
  node_integral h z η fun s hs =>
    node_kernel hs hη (abs_nonneg _) (by linarith [neg_le_abs (z-s)])

lemma node_right (h : μ ≤ box L) (hη : η ∈ sector) (q : L-z ≤ η/2) :
    η*(2*(1-2*η)*E μ-v μ (L-η)) ≤ 4*dev μ z := by
  apply node_integral h
  intro s hs
  have e := node_kernel (flip_mem hs) hη (abs_nonneg (z-s)) (by linarith [le_abs_self (z-s)])
  rw [show wt (L-s) = wt s by simp [wt],← G_flip η (L-s),sub_sub_cancel] at e
  exact e

lemma v_start (h : μ ≤ box L) : v μ 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_sector h] with s hs
  simp [G_left hs.1]

lemma local_test (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) (hz : z ∈ sector) :
    v μ z ≤ (1+A z)*D (v μ) (v ν) (v ξ) := by
  have p : 0 < 1+A z := by linarith [A_nonneg hz]
  rw [mul_comm,← div_le_iff₀ p]
  apply (green_fit h k l).lower
  rintro d ⟨a,b,c,i,j,_⟩
  have u : |a| ≤ d := by simpa [v_start h] using i _ zero_mem
  have v : |b| ≤ d := by simpa [v_start k] using j _ zero_mem
  rw [div_le_iff₀ p,A]
  linarith only [(abs_le.mp (i z hz)).2,mul_le_mul_of_nonneg_left
    (abs_le.mp u).2 (a_bounds hz).1,mul_le_mul_of_nonneg_left (abs_le.mp v).1 (b_bounds hz).1]

end Reuleaux
