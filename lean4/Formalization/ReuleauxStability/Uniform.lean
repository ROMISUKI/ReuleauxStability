import Formalization.ReuleauxStability.Green

/-! Uniform bounds of §2. The explicit constants need not be optimal. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter Real

variable {x r : ℝ} {μ ν ξ : Measure ℝ}

lemma weight_comparable (hx : x ∈ sector) :
    min x (L-x) ≤ 12*w x ∧ w x ≤ 2 * min x (L-x) := by
  have ha : (L-x)/2 ≤ a x := by
    apply (sin_lower (flip_mem hx)).trans
    rw [a, le_div_iff₀ S_pos]
    exact mul_le_of_le_one_right (sin_nonneg (flip_mem hx)) S_upper.le
  have hb : x/2 ≤ b x := by
    apply (sin_lower hx).trans
    rw [b, le_div_iff₀ S_pos]
    exact mul_le_of_le_one_right (sin_nonneg hx) S_upper.le
  have e := A_lower hx
  unfold A at e
  have hmin : min x (L-x)/2 ≤ min (a x) (b x) :=
    le_min (le_trans (by gcongr; exact min_le_right ..) ha)
      (le_trans (by gcongr; exact min_le_left ..) hb)
  have q : min x (L-x)/4 ≤ a x*b x := by
    rcases le_total (a x) (b x) with h|h
    · rw [min_eq_left h] at hmin
      linarith only [hmin,mul_le_mul_of_nonneg_left (show 1/2 ≤ b x by linarith)
        (a_bounds hx).1]
    · rw [min_eq_right h] at hmin
      linarith only [hmin,mul_le_mul_of_nonneg_right (show 1/2 ≤ a x by linarith)
        (b_bounds hx).1]
  have up : ∀ t ∈ sector, w t ≤ 2*t := by
    intro t ht
    have bt : b t ≤ 2*t := by
      rw [b,div_le_iff₀ S_pos]
      nlinarith only [sin_le ht.1,ht.1,mul_le_mul_of_nonneg_left S_lower.le ht.1]
    unfold w A
    linarith [(a_bounds ht).2]
  constructor
  · rw [← A_identity] at q
    linarith only [q,w_nonneg hx,mul_le_mul_of_nonneg_left (A_coarse x) (w_nonneg hx)]
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (up _ hx) (by simpa using up _ (flip_mem hx))

lemma strip_mass (h : μ ≤ box L) (hr : 0 < r) : mass μ ≤ 2*r + (12/r) * W μ := by
  have := cap_finite h
  let l := Icc 0 r
  let u := Icc (L-r) L
  have hl : MeasurableSet l := measurableSet_Icc
  have hu : MeasurableSet u := measurableSet_Icc
  have h0 : μ ≤ volume := h.trans Measure.restrict_le_self
  have len : ∀ c d : ℝ, c ≤ d → μ.real (Icc c d) ≤ d-c := by
    intro c d cd
    rw [← volume_real_Icc_of_le cd]
    exact ENNReal.toReal_mono (isCompact_Icc.measure_lt_top.ne) (h0 _)
  have bl : μ.real l ≤ r := by simpa [l] using len 0 r hr.le
  have bu : μ.real u ≤ r := by simpa [u] using len (L-r) L (by linarith)
  have il : Integrable (l.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hl
  have iu : Integrable (u.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hu
  have ilu : Integrable (fun x => l.indicator (1 : ℝ → ℝ) x + u.indicator 1 x) μ := il.add iu
  have iw := (integrable_sector h continuous_w).const_mul (12/r)
  have le : (∫ _ : ℝ, (1:ℝ) ∂μ) ≤
      ∫ x, l.indicator 1 x + u.indicator 1 x + (12/r)*w x ∂μ := by
    apply integral_mono_ae (integrable_const _) (ilu.add iw)
    filter_upwards [ae_sector h] with x hx
    simp only [Pi.add_apply]
    have hw := mul_nonneg (by positivity : 0 ≤ 12/r) (w_nonneg hx)
    have v : 0 ≤ u.indicator (1 : ℝ → ℝ) x := indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases left : x ∈ l
    · rw [indicator_of_mem left,Pi.one_apply]
      linarith
    rw [indicator_of_notMem left]
    by_cases right : x ∈ u
    · rw [indicator_of_mem right,Pi.one_apply]
      linarith
    rw [indicator_of_notMem right,zero_add,zero_add,div_mul_eq_mul_div,le_div_iff₀ hr]
    have e : r ≤ min x (L-x) :=
      le_min (le_of_not_ge fun ge => left ⟨hx.1,ge⟩)
        (by by_contra! lt; exact right ⟨by linarith,hx.2⟩)
    simpa using e.trans (weight_comparable hx).1
  rw [integral_const,smul_eq_mul,mul_one,integral_add ilu iw,integral_add il iu,
    integral_indicator_one hl,integral_indicator_one hu,integral_const_mul] at le
  unfold mass W
  linarith

theorem mass_sqrt (h : μ ≤ box L) : mass μ ≤ 14 * √(W μ) := by
  by_cases e : μ = 0
  · simp [e,mass,W]
  have p := W_pos h e
  have s := sqrt_pos.mpr p
  apply (strip_mass h s).trans_eq
  rw [div_mul_eq_mul_div, ← sq_sqrt p.le, sqrt_sq s.le]
  field_simp
  ring

lemma interaction_mass_bound (h : μ ≤ box L) :
    interaction μ ≤ (1+S)*W μ * mass μ := by
  have := cap_finite h
  have le := integral_mono_ae (integrable_v h h) (integrable_const ((1+S)*W μ))
    ((ae_sector h).mono fun _ hx => v_bound h hx)
  rw [integral_const,smul_eq_mul,mul_comm] at le
  exact le

lemma interaction_bound (h : μ ≤ box L) (e : W μ ≤ r) :
    interaction μ ≤ 28 * √r * W μ := by
  refine (interaction_mass_bound h).trans ?_
  have p := W_nonneg h
  have m : 0 ≤ mass μ := measureReal_nonneg
  have a : mass μ ≤ 14*√r := (mass_sqrt h).trans (by gcongr)
  calc
    _ ≤ 2 * W μ * (14*√r) := by gcongr; linarith [S_upper]
    _ = _ := by ring

theorem Q_uniform (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    0 ≤ Q μ ν ξ ∧ Q μ ν ξ ≤ 28 * √(M μ ν ξ) ^ 3 := by
  have r := W_nonneg h
  have s := W_nonneg k
  have t := W_nonneg l
  have e : 0 ≤ M μ ν ξ := by unfold M; linarith
  unfold Q
  refine ⟨add_nonneg (add_nonneg (interaction_nonneg h) (interaction_nonneg k))
    (interaction_nonneg l), ?_⟩
  rw [pow_succ,sq_sqrt e]
  have a := interaction_bound h (show W μ ≤ M μ ν ξ by unfold M; linarith)
  have b := interaction_bound k (show W ν ≤ M μ ν ξ by unfold M; linarith)
  have c := interaction_bound l (show W ξ ≤ M μ ν ξ by unfold M; linarith)
  unfold M at *
  linarith

theorem linearized_lower_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    (2/√3)*D (v μ) (v ν) (v ξ) - 28 * √(M μ ν ξ) ^ 3 ≤ M μ ν ξ - Q μ ν ξ := by
  have e : (2/√3)*D (v μ) (v ν) (v ξ) ≤ M μ ν ξ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < √3)]
    have t := green_bound h k l
    rw [S_eq] at t
    linarith
  linarith [(Q_uniform h k l).2]

end Reuleaux
