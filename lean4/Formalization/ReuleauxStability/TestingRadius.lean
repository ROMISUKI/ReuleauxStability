import Formalization.ReuleauxStability.ExtraLimits

/-! §6. The example with one extra interval on either side, at
depth `r*s`. Its normalized tails have distinct limits below and
above `r`, even though the six limiting densities are unchanged. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

def sideBand (r s : ℝ) := (volume : Measure ℝ).restrict (Ioc (r*s) (r*s+s^2))
def augmentedSide (r s : ℝ) := box s + sideBand r s
def sideBody (r : ℝ) := extension (augmentedSide r) (fun _ => 0)

variable {s r t R : ℝ}

lemma side_inside (r : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), r*s+s^2 < L := by
  have e := (right_zero.const_mul r).add (right_zero.pow 2)
  norm_num at e
  exact e.eventually (Iio_mem_nhds L_pos)

lemma side_cap (h : 1 < r) (p : 0 < s) : augmentedSide r s ≤ box (r*s+s^2) := by
  have l := le_mul_of_one_le_left p.le h.le
  have d : Disjoint (Ioc 0 s) (Ioc (r*s) (r*s+s^2)) :=
    disjoint_left.mpr fun _ a b => b.1.not_ge (a.2.trans l)
  rw [augmentedSide,box,sideBand,← Measure.restrict_union d measurableSet_Ioc]
  exact Measure.restrict_mono (union_subset
    (Ioc_subset_Ioc le_rfl (l.trans (le_add_of_nonneg_right (sq_nonneg _))))
    (Ioc_subset_Ioc (p.le.trans l) le_rfl)) le_rfl

lemma side_core (e : s ≤ t) (f : t ≤ r*s) : core (augmentedSide r s) t = box s := by
  have d : Iic t ∩ Ioc (r*s) (r*s+s^2) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.1.not_ge (le_trans h.1 f)
  rw [augmentedSide,core,Measure.restrict_add,sideBand,Measure.restrict_restrict
    (t:=Ioc (r*s) (r*s+s^2)) measurableSet_Iic,d,Measure.restrict_empty,add_zero]
  exact core_eq_of_cap le_rfl e

lemma middle_zero : middle 0 = 0 := by simp [middle,band]

theorem side_estimates (h : 1 < r) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    need (augmentedSide r s) 0 - capHeight s/S ∈ Icc 0 (2*(r+1)*s^3) ∧
    |W (augmentedSide r s) - W (box s) - kappa*r*s^3| ≤ (2*(r+1)^2+1)*s^4 := by
  have t := (right_zero.const_mul r).add (right_zero.pow 2)
  norm_num at t
  filter_upwards [split_range,side_inside r,t.eventually (Iio_mem_nhds zero_lt_one)] with s p l j
  have b₀ := box_cap p.2.1
  have i : sideBand r s ≤ box L := Measure.restrict_mono
    (Ioc_subset_Ioc (mul_nonneg (by linarith : 0 ≤ r) p.1.le) l.le) le_rfl
  have := cap_finite i
  have e (y : ℝ) : (∫ _ : ℝ, y ∂sideBand r s) = s^2*y := by
    rw [integral_const,smul_eq_mul,sideBand,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      add_sub_cancel_left,max_eq_left (sq_nonneg s)]
  have a : ∀ᵐ x ∂sideBand r s, x ∈ sector ∧ r*s < x ∧ x ≤ r*s+s^2 ∧ x ≤ (r+1)*s ∧ x ≤ 1 := by
    filter_upwards [ae_sector i,ae_restrict_mem (s:=Ioc (r*s) (r*s+s^2)) measurableSet_Ioc] with x u v
    exact ⟨u,v.1,v.2,by linarith [v.2,pow_le_of_le_one p.1.le p.2.2 (by decide : 2 ≠ 0)],
      v.2.trans (le_of_lt j)⟩
  rw [need,middle_zero,integral_zero_measure,sub_zero,augmentedSide,integral_add_measure
      (integrable_sector b₀ continuous_b) (integrable_sector i continuous_b),
    integral_b p.1.le,add_sub_cancel_left,add_W b₀ i,add_sub_cancel_left]
  refine ⟨⟨integral_nonneg_of_ae (a.mono fun _ hx => (b_bounds hx.1).1),?_⟩,?_⟩
  · have u : (∫ x, b x ∂sideBand r s) ≤ ∫ _ : ℝ, 2*((r+1)*s) ∂sideBand r s := by
      apply integral_mono_ae (integrable_sector i continuous_b) (integrable_const _)
      filter_upwards [a] with x hx
      rw [b_formula]
      linarith only [mul_le_of_le_one_left (sin_nonneg hx.1) kappa_le,sin_le hx.1.1,hx.2.2.2.1]
    rw [e] at u
    exact u.trans_eq (by ring)
  have u : (∫ x, w x ∂sideBand r s) ≤ ∫ _ : ℝ, kappa*(r*s)+s^2 ∂sideBand r s := by
    apply integral_mono_ae (integrable_sector i continuous_w) (integrable_const _)
    filter_upwards [a] with x hx
    rw [show w x = kappa*sin x-capHeight x by rw [w,A_formula,kappa,capHeight]; ring]
    linarith only [capHeight_nonneg x,mul_le_mul_of_nonneg_left
      ((sin_le hx.1.1).trans hx.2.2.1) kappa_pos.le,mul_le_of_le_one_left (sq_nonneg s) kappa_le]
  have v : (∫ _ : ℝ, kappa*(r*s)-2*((r+1)*s)^2 ∂sideBand r s) ≤ ∫ x, w x ∂sideBand r s := by
    apply integral_mono_ae (integrable_const _) (integrable_sector i continuous_w)
    filter_upwards [a] with x hx
    linarith only [weight_lower hx.1 le_rfl,mul_le_mul_of_nonneg_left hx.2.1.le kappa_pos.le,
      pow_le_pow_left₀ hx.1.1 hx.2.2.2.1 2,mul_le_of_le_one_right (sq_nonneg x) hx.2.2.2.2,
      sq_nonneg x]
  rw [e] at u v
  rw [W]
  exact abs_le.mpr ⟨by linarith only [v,show 0 ≤ s^4 by positivity],
    by linarith only [u,show 0 ≤ (r+1)^2*s^4 by positivity]⟩

lemma side_scales (r : ℝ) :
    Tendsto (fun s => r*s/s) (𝓝[>] 0) (𝓝 r) ∧
    Tendsto (fun s => (r*s+s^2)/s) (𝓝[>] 0) (𝓝 r) := by
  have l := right_zero.const_add r
  rw [add_zero] at l
  refine ⟨tendsto_const_nhds.congr' (split_range.mono fun _ p =>
    (mul_div_cancel_right₀ r p.1.ne').symm),l.congr' ?_⟩
  filter_upwards [split_range] with s p
  have v := p.1
  field_simp

theorem side_weight (h : 1 < r) :
    Tendsto (fun s => (W (augmentedSide r s)-W (box s))/s^3)
      (𝓝[>] 0) (𝓝 (kappa*r)) := by
  apply remainder_limit (C:=2*(r+1)^2+1)
  filter_upwards [split_range,side_estimates h] with s p e
  rw [div_sub' (pow_ne_zero 3 p.1.ne'),abs_div,abs_of_pos (pow_pos p.1 3),
    div_le_iff₀ (pow_pos p.1 3),mul_comm (s^3) (kappa*r),mul_assoc _ s (s^3),← pow_succ']
  exact e.2

lemma side_data (h : 1 < r) : ∀ᶠ s in 𝓝[>] (0:ℝ), ExtraData (augmentedSide r s) 0 s := by
  have i : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r*s :=
    split_range.mono fun _ p => p.1.trans_le (le_mul_of_one_le_left p.1.le h.le)
  apply extra_data _ tendsto_const_nhds
  · have l := base_closure_limit.add (right_zero.const_mul (2*(r+1)))
    rw [mul_zero,add_zero] at l
    apply base_closure_limit.squeeze' l
    · filter_upwards [split_range,side_estimates h] with s p e
      rw [integral_b p.1.le]
      exact div_le_div_of_nonneg_right (sub_nonneg.mp e.1.1) (sq_nonneg s)
    filter_upwards [split_range,side_estimates h] with s p e
    rw [integral_b p.1.le,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (pow_pos p.1 2)]
    linarith only [e.1.2]
  filter_upwards [split_range,side_inside r,i] with s p e q
  exact ⟨(side_cap h p.1).trans (box_cap ⟨add_nonneg q.le (sq_nonneg _),e.le⟩),le_rfl⟩

theorem side_compensation (h : 1 < r) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    balanceLength (need (augmentedSide r s) 0) - compensate s ∈ Icc 0 (2*(r+1)*s^3) := by
  filter_upwards [split_range,side_estimates h,side_data h] with s p e a
  have m : MonotoneOn (fun x => W (box x)) sector := by
    intro x _ y hy xy
    exact integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl xy) le_rfl)
      ((ae_sector (box_cap hy)).mono fun _ z => w_nonneg z) (integrable_sector (box_cap hy) continuous_w)
  have l := half_sector a.inside
  have u := comp_mem p.2.1
  have j := a.length.2
  have k := compensation_sum p.2.1
  have b : compensate s ≤ balanceLength (need (augmentedSide r s) 0) := by
    by_contra! f
    linarith only [m l u f.le,e.1.1,f,j,k]
  exact ⟨sub_nonneg.mpr b,by linarith only [m u l b,e.1.2,j,k]⟩

lemma side_opposite (h : 1 < r) :
    Tendsto (fun s => W (oppositeStrips (augmentedSide r s) 0)/s^3) (𝓝[>] 0) (𝓝 0) := by
  apply opposite_limit (Z:=fun _ => 0) (side_data h)
  simp [middle_zero,W]

lemma side_family (h : 1 < r) : ExtraFamily (augmentedSide r) (fun _ => 0) (2*(kappa*r)) := by
  refine ⟨side_data h,Eventually.of_forall fun s t => ?_,?_⟩
  · rw [augmentedSide,add_apply]
    exact le_self_add
  have l := ((side_weight h).const_mul 2).add (side_opposite h)
  rw [add_zero] at l
  apply l.congr'
  filter_upwards [side_data h] with s a
  rw [extension,a.total]
  ring

lemma side_tail_inner (h : 1 < r) (q : 1 < R) (l : R < r) :
    Tendsto (fun s => tailEvent (sideBody r s) 0 (R*distanceScale (sideBody r s))/s)
      (𝓝[>] 0) (𝓝 (2*r)) := by
  have f := side_family h
  have a := (scale_limit f.distance).const_mul R
  rw [mul_one] at a
  rw [show 2*r=2*(kappa*r)/kappa by have := kappa_pos; field_simp]
  apply f.tail_at
  filter_upwards [f.outer q,a.eventually (Iio_mem_nhds l),split_range] with s i j p
  rw [← mul_div_assoc,div_lt_iff₀ p.1] at j
  exact side_core i j.le

lemma side_tail_outer (h : 1 < r) (l : r < R) :
    Tendsto (fun s => tailEvent (sideBody r s) 0 (R*distanceScale (sideBody r s))/s)
      (𝓝[>] 0) (𝓝 0) := by
  have f := side_family h
  have a := (scale_limit f.distance).const_mul R
  rw [mul_one] at a
  have t : Tendsto (fun s => tailWeight (sideBody r s) (R*distanceScale (sideBody r s))/s^3)
      (𝓝[>] 0) (𝓝 0) := by
    apply (side_opposite h).congr'
    filter_upwards [side_data h,((side_scales r).2.eventually_lt a l),split_range] with s e i p
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right p.1] at i
    unfold sideBody extension
    unfold extension at i
    rw [e.tail,core_eq_of_cap (side_cap h p.1) i.le,sub_self,mul_zero,zero_add]
  simpa only [zero_div,sideBody] using tail_limit (f.small.good.mono fun _ v => v.1)
    f.mass_limit (f.radius R) t

theorem single_radius_insufficient (h : 1 < r) :
    Small (𝓝[>] 0) (sideBody r) ∧
    Tendsto (fun s => d (sideBody r s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) ∧
    (∀ R : ℝ, r < R →
      Tendsto (fun s => tailEvent (sideBody r s) 0 (R*√(2*d (sideBody r s)))/√(d (sideBody r s)))
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ R : ℝ, 1 < R → R < r →
      Tendsto (fun s => tailEvent (sideBody r s) 0 (R*√(2*d (sideBody r s)))/√(d (sideBody r s)))
        (𝓝[>] 0) (𝓝 (2*r/√(1/2)))) := by
  have f := side_family h
  have u : Tendsto (fun s => √(d (sideBody r s))/s) (𝓝[>] 0) (𝓝 (√(1/2))) := by
    apply f.distance.sqrt.congr'
    filter_upwards [split_range] with s p
    rw [sqrt_div (d_nonneg _),sqrt_sq p.1.le]
    rfl
  refine ⟨f.small,f.distance,fun R l => ?_,fun R q l => ?_⟩
  · have t := (side_tail_outer h l).div u (by positivity)
    rw [zero_div] at t
    exact t.congr' (split_range.mono fun _ p => div_div_div_cancel_right₀ p.1.ne' _ _)
  exact ((side_tail_inner h q l).div u (by positivity)).congr'
    (split_range.mono fun _ p => div_div_div_cancel_right₀ p.1.ne' _ _)

theorem side_not_sharp (h : 1 < r) :
    ¬ Tendsto (fun s => gain (sideBody r s)) (𝓝[>] 0) (𝓝 beta) := by
  intro t
  obtain ⟨R,p,q⟩ := exists_between h
  have u := (side_family h).small
  have i := u.tails t (u.necessary t (side_family h).selected.1) R p
  have a := (single_radius_insufficient h).2.2.2 R p q
  have j : Tendsto (fun s => tailEvent (sideBody r s) 0 (R*√(2*d (sideBody r s)))/√(d (sideBody r s)))
      (𝓝[>] 0) (𝓝 0) := by
    apply i.congr'
    filter_upwards [u.good,((side_family h).radius R).eventually (Iio_mem_nhds L_pos)] with s v l
    exact congrArg (· /√(d (sideBody r s))) (switch_tails v.1 l).1.symm
  have b : 0 < r := zero_lt_one.trans h
  exact (show (2*r)/√(1/2) ≠ 0 by positivity) (tendsto_nhds_unique a j)

end Reuleaux
