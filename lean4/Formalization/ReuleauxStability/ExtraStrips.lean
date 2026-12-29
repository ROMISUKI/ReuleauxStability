import Formalization.ReuleauxStability.InteriorLimits
import Formalization.ReuleauxStability.GreenRecovery

/-! §6. A common closure equation for the two examples with added
intervals. The two incident measures are reflections of one another;
the opposite sector has two compensators and an optional middle band. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

def middle (z : ℝ) := band (L/2) z
def need (μ : Measure ℝ) (z : ℝ) := (∫ x, b x ∂μ) - ∫ x, a x ∂middle z

variable {μ : Measure ℝ} {s t z y : ℝ}

lemma ends_integrals (h : t ∈ sector) :
    (∫ x, a x ∂ends t) = t+W (box t) ∧ (∫ x, b x ∂ends t) = t+W (box t) := by
  obtain ⟨i,j,_⟩ := twoEnds_integrals h h
  change (∫ x, a x ∂ends t) = _ at i
  change (∫ x, b x ∂ends t) = _ at j
  rw [i,j,← near_integral h.1,integral_a h.1,farWeight,box_weight h,kappa]
  constructor <;> ring

lemma balance_exists (h : y ∈ Ioc 0 (L/2)) :
    ∃ t ∈ Ioc 0 y, t+W (box t) = y := by
  let f := fun t => sin t+kappa*capHeight t
  have c : Continuous f := by unfold f capHeight; fun_prop
  have e (x : ℝ) (hx : x ∈ Icc 0 y) : f x = x+W (box x) := by
    rw [box_weight (half_sector ⟨hx.1,hx.2.trans h.2⟩)]
    unfold f; ring
  have a : f 0 = 0 := by simp [f,capHeight]
  have b : y ≤ f y := by
    rw [e _ ⟨h.1.le,le_rfl⟩]
    exact le_add_of_nonneg_right (W_nonneg (box_cap (half_sector (Ioc_subset_Icc_self h))))
  obtain ⟨t,u,i⟩ := intermediate_value_Icc h.1.le c.continuousOn
    (show y ∈ Icc (f 0) (f y) from ⟨a.trans_le h.1.le,b⟩)
  exact ⟨t,⟨lt_of_le_of_ne u.1 (by rintro rfl; linarith [h.1]),u.2⟩,(e _ u).symm.trans i⟩

open Classical in
def balanceLength (y : ℝ) :=
  if p : y ∈ Ioc 0 (L/2) then (balance_exists p).choose else 0

lemma balance_spec (h : y ∈ Ioc 0 (L/2)) :
    balanceLength y ∈ Ioc 0 y ∧ balanceLength y+W (box (balanceLength y)) = y := by
  unfold balanceLength
  rw [dite_eq_left h]
  exact (balance_exists h).choose_spec

def oppositeStrips (μ : Measure ℝ) (z : ℝ) := ends (balanceLength (need μ z)) + middle z

lemma opposite_cap (p : t ∈ halfSector) (q : z ∈ halfSector) (l : t+z ≤ L/2) :
    ends t + middle z ≤ box L := by
  have i : Disjoint (Ioc (0:ℝ) t) (Ioc (L-t) L) := disjoint_left.mpr
    fun _ a b => by linarith [p.2,a.2,b.1]
  have j : Disjoint (Ioc (0:ℝ) t ∪ Ioc (L-t) L) (Ioc (L/2-z) (L/2+z)) := by
    apply disjoint_left.mpr
    rintro _ (a|a) b
    · linarith [a.2,b.1]
    linarith [a.1,b.2]
  rw [ends,box,rightStrip,middle,band,← Measure.restrict_union i measurableSet_Ioc,
    ← Measure.restrict_union j measurableSet_Ioc]
  exact Measure.restrict_mono (union_subset (union_subset
    (Ioc_subset_Ioc le_rfl (half_sector p).2)
    (Ioc_subset_Ioc (flip_mem (half_sector p)).1 le_rfl))
    (Ioc_subset_Ioc (by linarith [q.2]) (by linarith [q.2]))) le_rfl

structure ExtraData (μ : Measure ℝ) (z s : ℝ) : Prop where
  cap : μ ≤ box L
  mid : z ∈ halfSector
  room : 2*s^2+z < L/2
  size : need μ z ∈ Ioc 0 (2*s^2)

lemma ExtraData.length (h : ExtraData μ z s) :
    balanceLength (need μ z) ∈ Ioc 0 (2*s^2) ∧
    balanceLength (need μ z)+W (box (balanceLength (need μ z))) = need μ z := by
  obtain ⟨i,j⟩ := balance_spec (show need μ z ∈ Ioc 0 (L/2) from
    ⟨h.size.1,by linarith [h.room,h.size.2,h.mid.1]⟩)
  exact ⟨⟨i.1,i.2.trans h.size.2⟩,j⟩

lemma ExtraData.inside (h : ExtraData μ z s) : balanceLength (need μ z) ∈ halfSector :=
  ⟨h.length.1.1.le,by linarith [h.length.1.2,h.room,h.mid.1]⟩

lemma ExtraData.other (h : ExtraData μ z s) : oppositeStrips μ z ≤ box L :=
  opposite_cap h.inside h.mid (by linarith [h.length.1.2,h.room])

lemma ExtraData.closure (h : ExtraData μ z s) : Matched μ (oppositeStrips μ z) (rev μ) := by
  have i := ends_cap h.inside.2
  have j : middle z ≤ box L := band_cap h.mid.2
  have r := band_join h.mid.1
  change (∫ x, b x ∂middle z) = ∫ x, a x ∂middle z at r
  obtain ⟨l,k⟩ := ends_integrals (half_sector h.inside)
  rw [Matched,Join,Join,Join,oppositeStrips,
    integral_add_measure (integrable_sector i continuous_a) (integrable_sector j continuous_a),
    integral_add_measure (integrable_sector i continuous_b) (integrable_sector j continuous_b),
    l,k,r,h.length.2,need,sub_add_cancel,rev_integral μ continuous_a,rev_integral μ continuous_b]
  simp only [a_flip,b_flip,and_self]

lemma ExtraData.weight (h : ExtraData μ z s) :
    |W (oppositeStrips μ z)-W (middle z)| ≤ 4*s^4 := by
  have p := half_sector h.inside
  rw [oppositeStrips,add_W (ends_cap h.inside.2) (show middle z ≤ box L from band_cap h.mid.2),
    add_sub_cancel_right,
    abs_of_nonneg (W_nonneg (ends_cap h.inside.2)),ends_weight p]
  linarith only [box_weight_le p,pow_le_pow_left₀ p.1 h.length.1.2 2]

open Classical in
def extendedBody (μ : Measure ℝ) (z : ℝ) :=
  if p : ∃ K, Realizes K μ (oppositeStrips μ z) (rev μ) then p.choose else triangle

lemma ExtraData.realizes (h : ExtraData μ z s) :
    Realizes (extendedBody μ z) μ (oppositeStrips μ z) (rev μ) := by
  have e := green_realization h.cap h.other (rev_cap h.cap) h.closure
  rw [extendedBody,dite_eq_left e]
  exact e.choose_spec

lemma ExtraData.measures (h : ExtraData μ z s) :
    μ₀ (extendedBody μ z) = μ ∧ μ₁ (extendedBody μ z) = oppositeStrips μ z ∧
    μ₂ (extendedBody μ z) = rev μ := h.realizes.measures h.cap h.other (rev_cap h.cap)

lemma ExtraData.total (h : ExtraData μ z s) :
    sectorMass (extendedBody μ z) = 2*W μ + W (oppositeStrips μ z) := by
  rw [sectorMass,M,h.measures.1,h.measures.2.1,h.measures.2.2,rev_W]; ring

variable {U : ℝ → Measure ℝ} {Z : ℝ → ℝ} {m : ℝ}

lemma extra_data (c : ∀ᶠ s in 𝓝[>] (0:ℝ), U s ≤ box L ∧ 0 ≤ Z s)
    (t : Tendsto Z (𝓝[>] 0) (𝓝 0))
    (b : Tendsto (fun s => need (U s) (Z s)/s^2) (𝓝[>] 0) (𝓝 kappa)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ExtraData (U s) (Z s) s := by
  have l := ((right_zero.pow 2).const_mul 2).add t
  norm_num at l
  filter_upwards [c,l.eventually (Iio_mem_nhds (half_pos L_pos)),split_range,
    b.eventually (Ioo_mem_nhds kappa_pos (by linarith [kappa_le] : kappa < 2))] with s a e p h
  exact ⟨a.1,⟨a.2,by linarith [sq_nonneg s]⟩,e,
    by simpa only [zero_mul] using (lt_div_iff₀ (pow_pos p.1 2)).mp h.1,
    ((div_lt_iff₀ (pow_pos p.1 2)).mp h.2).le⟩

lemma opposite_limit (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ExtraData (U s) (Z s) s)
    (b : Tendsto (fun s => W (middle (Z s))/s^3) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun s => W (oppositeStrips (U s) (Z s))/s^3) (𝓝[>] 0) (𝓝 m) := by
  have t : Tendsto (fun s => (W (oppositeStrips (U s) (Z s))-W (middle (Z s)))/s^3)
      (𝓝[>] 0) (𝓝 0) := by
    apply remainder_limit (C:=4)
    filter_upwards [h,split_range] with s d p
    rw [sub_zero,abs_div,abs_of_pos (pow_pos p.1 3),div_le_iff₀ (pow_pos p.1 3),
      show 4*s*s^3=4*s^4 by ring]
    exact d.weight
  simpa only [← add_div,sub_add_cancel,zero_add] using t.add b

lemma cubic_to_square {f : ℝ → ℝ}
    (h : Tendsto (fun s => f s/s^3) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun s => f s/s^2) (𝓝[>] 0) (𝓝 0) := by
  have t := h.mul right_zero
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [split_range] with s p
  rw [pow_succ _ 2,← div_div,div_mul_cancel₀ _ p.1.ne']

lemma base_closure_limit :
    Tendsto (fun s => (∫ t, b t ∂box s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
  have e : Tendsto (fun s => capHeight s/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
    apply remainder_limit (C:=1)
    filter_upwards [split_range] with s p
    rw [div_sub' (pow_ne_zero 2 p.1.ne'),abs_div,abs_of_pos (pow_pos p.1 2),
      div_le_iff₀ (pow_pos p.1 2),mul_one_div]
    exact (height_taylor p.1.le p.2.2).trans (by
      linarith only [pow_le_pow_of_le_one p.1.le p.2.2 (by decide : 3 ≤ 4)])
  rw [kappa,← div_div]
  apply (e.div_const S).congr'
  filter_upwards [split_range] with s p
  rw [integral_b p.1.le,div_right_comm]

end Reuleaux
