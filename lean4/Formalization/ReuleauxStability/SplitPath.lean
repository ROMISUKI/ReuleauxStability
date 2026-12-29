import Formalization.ReuleauxStability.StripValues

/-! Continuity of the split-switch construction in the Hausdorff metric. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory

variable {s t x : ℝ}

lemma box_variation (hs : s ∈ sector) (ht : t ∈ sector) (hx : x ∈ sector) :
    |v (box s) x-v (box t) x| ≤ |s-t| := by
  have c : Continuous (G x) := by unfold G; fun_prop
  rw [v,v,box,box,← intervalIntegral.integral_of_le hs.1,
    ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    ← Real.norm_eq_abs,← one_mul |s-t|]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have h : y ∈ sector := uIcc_subset_Icc ht hs (uIoc_subset_uIcc hy)
  rw [Real.norm_eq_abs,abs_of_nonneg (G_nonneg hx h)]
  apply (G_peak hx h).trans
  rw [G_left le_rfl]
  exact (mul_le_of_le_one_left (a_bounds h).1 (sin_le_one y)).trans (a_bounds h).2

lemma ends_variation (hs : s ∈ sector) (ht : t ∈ sector) (hx : x ∈ sector) :
    |v (ends s) x-v (ends t) x| ≤ 2*|s-t| := by
  rw [ends_value hs,ends_value ht,add_sub_add_comm,two_mul]
  exact (abs_add_le ..).trans (add_le_add (box_variation hs ht hx)
    (box_variation hs ht (flip_mem hx)))

lemma split_variation (hs : s ∈ sector) (ht : t ∈ sector) :
    dist (splitBody s) (splitBody t) ≤ |s-t|+2*|compensate s-compensate t| := by
  obtain ⟨_,_,i,j,k⟩ := split_data hs
  obtain ⟨_,_,a,b,c⟩ := split_data ht
  have p : 0 ≤ 2*|compensate s-compensate t| := by positivity
  apply three_dist (split_width s) (split_width t) (by positivity)
  · intro x hx
    have e := box_variation hs ht hx
    rw [i hx,a hx,f₀,f₀,sub_sub_sub_cancel_right] at e
    exact e.trans (le_add_of_nonneg_right p)
  · intro x hx
    have e := ends_variation (comp_mem hs) (comp_mem ht) hx
    rw [j hx,b hx,f₁,f₁,neg_sub_neg,sub_sub_sub_cancel_right,abs_sub_comm] at e
    exact e.trans (le_add_of_nonneg_left (abs_nonneg _))
  · intro x hx
    have e := box_variation hs ht (flip_mem hx)
    rw [← right_value hs.1,← right_value ht.1,k hx,c hx,f₂,f₂,sub_sub_sub_cancel_right] at e
    exact e.trans (le_add_of_nonneg_right p)

theorem split_continuous : ContinuousOn splitBody sector := by
  intro s hs
  have c : Continuous compensate := by unfold compensate; fun_prop
  have e : Continuous (fun t => |t-s|+2*|compensate t-compensate s|) := by fun_prop
  have u := e.continuousWithinAt (x:=s) (s:=sector)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε p
  obtain ⟨δ,d,b⟩ := Metric.continuousWithinAt_iff.mp u ε p
  refine ⟨δ,d,fun t ht z => (split_variation ht hs).trans_lt ?_⟩
  have q := b ht z
  simpa [Real.dist_eq,abs_of_nonneg (show 0 ≤ |t-s|+2*|compensate t-compensate s| by positivity)]
    using q

theorem split_zero : d (splitBody 0) = 0 := by
  apply le_antisymm _ (d_nonneg _)
  exact (d_le_dist _).trans ((split_close zero_mem zero_le_one).trans (by norm_num))

theorem split_levels {s : ℝ} (hs : s ∈ sector) {t : ℝ} (ht : t ∈ Icc 0 (d (splitBody s))) :
    ∃ r ∈ Icc (0:ℝ) s, d (splitBody r) = t := by
  have c : ContinuousOn (fun r => d (splitBody r)) (Icc 0 s) :=
    d_continuous.comp_continuousOn (split_continuous.mono (Icc_subset_Icc le_rfl hs.2))
  exact intermediate_value_Icc hs.1 c (show t ∈ Icc (d (splitBody 0)) _ by rwa [split_zero])

end Reuleaux
