import Formalization.ReuleauxStability.Cubic

/-! Outward coordinates at the two ends of a sector. The interaction
between the halves is fourth order; mass imbalance is second order. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter

def rev (μ : Measure ℝ) := μ.map (fun x => L-x)
def left (μ : Measure ℝ) := μ.restrict (Iic (L/2))
def right (μ : Measure ℝ) := rev (μ.restrict (Iic (L/2))ᶜ)
abbrev Half (μ : Measure ℝ) := μ ≤ box (L/2)
abbrev halfSector := Icc (0:ℝ) (L/2)

variable {μ ν ξ : Measure ℝ} {x X : ℝ}

lemma half_cap (h : Half μ) : μ ≤ box L := h.trans (box_cap half_mem)
lemma half_sector (hx : x ∈ halfSector) : x ∈ sector := ⟨hx.1,hx.2.trans half_mem.2⟩
lemma ae_cap (h : μ ≤ box X) : ∀ᵐ x ∂μ, x ∈ Icc 0 X :=
  ae_mono h ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)

lemma rev_rev (μ : Measure ℝ) : rev (rev μ) = μ := by
  unfold rev
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp

lemma rev_box : rev (box L) = box L := by
  have e : (fun x => L-x) ⁻¹' Ico 0 L = Ioc 0 L := by
    ext x
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have m : (volume : Measure ℝ).map (fun x => L-x) = volume :=
    (volume.measurePreserving_sub_left L).map_eq
  rw [rev,box,← e,← Measure.restrict_map (by fun_prop) measurableSet_Ico,m,e,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]

lemma rev_cap (h : μ ≤ box L) : rev μ ≤ box L :=
  (Measure.map_mono h (by fun_prop : Measurable (fun x => L-x))).trans_eq rev_box

lemma cap_restrict (h : μ ≤ box L) (X : ℝ) : μ.restrict (Iic X) ≤ box X := by
  apply (Measure.restrict_mono_measure h _).trans
  rw [box,Measure.restrict_restrict measurableSet_Iic]
  apply Measure.restrict_mono _ le_rfl
  exact fun _ hx => ⟨hx.2.1,hx.1⟩

lemma left_cap (h : μ ≤ box L) : Half (left μ) := cap_restrict h _
lemma right_half (h : μ ≤ box L) : Half (right μ) := by
  apply le_trans _ (cap_restrict (rev_cap h) (L/2))
  rw [rev,Measure.restrict_map (by fun_prop) measurableSet_Iic]
  apply Measure.map_mono _ (by fun_prop)
  apply Measure.restrict_mono _ le_rfl
  intro x hx
  change L-x ≤ L/2
  have q : ¬ x ≤ L/2 := hx
  linarith

lemma halves (μ : Measure ℝ) : left μ + rev (right μ) = μ := by
  rw [left,right,rev_rev,Measure.restrict_add_restrict_compl measurableSet_Iic]

lemma rev_integral (μ : Measure ℝ) {f : ℝ → ℝ} (c : Continuous f) :
    (∫ x, f x ∂rev μ) = ∫ x, f (L-x) ∂μ :=
  integral_map (by fun_prop) c.aestronglyMeasurable

lemma rev_v (μ : Measure ℝ) (x : ℝ) : v (rev μ) x = v μ (L-x) := by
  rw [v,rev_integral _ (show Continuous (G x) by unfold G; fun_prop),v]
  exact integral_congr_ae (ae_of_all _ fun s => by
    change G x (L-s) = G (L-x) s
    rw [← G_flip x (L-s),sub_sub_cancel])

lemma rev_W (μ : Measure ℝ) : W (rev μ) = W μ := by
  simp only [W,rev_integral _ continuous_w,w_flip]

lemma rev_interaction (h : μ ≤ box L) : interaction (rev μ) = interaction μ := by
  have e := (integrable_v (rev_cap h) (rev_cap h)).aestronglyMeasurable
  unfold rev at e
  rw [interaction,rev,integral_map (by fun_prop) e]
  exact integral_congr_ae (ae_of_all _ fun x => by
    change v (rev μ) (L-x) = v μ x
    rw [rev_v,sub_sub_cancel])

lemma add_v (h : μ ≤ box L) (k : ν ≤ box L) : v (μ+ν) = v μ+v ν := by
  funext x
  have c : Continuous (G x) := by unfold G; fun_prop
  exact integral_add_measure (integrable_sector h c) (integrable_sector k c)

lemma add_W (h : μ ≤ box L) (k : ν ≤ box L) : W (μ+ν) = W μ+W ν :=
  integral_add_measure (integrable_sector h continuous_w) (integrable_sector k continuous_w)

lemma halves_v (h : μ ≤ box L) : v (left μ)+v (rev (right μ)) = v μ := by
  rw [← add_v (half_cap (left_cap h)) (rev_cap (half_cap (right_half h))),halves]

lemma halves_W (h : μ ≤ box L) : W (left μ)+W (right μ) = W μ := by
  rw [← rev_W (right μ),← add_W (half_cap (left_cap h)) (rev_cap (half_cap (right_half h))),halves]

lemma mixed_v (h : μ ≤ box L) (k : ν ≤ box L) : (∫ x, v μ x ∂ν) = ∫ x, v ν x ∂μ := by
  have := cap_finite h
  have := cap_finite k
  unfold v
  rw [integral_integral_swap (f:=G) (integrable_G k h)]
  exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ (G_comm · x)))

lemma interaction_add (h : μ ≤ box L) (k : ν ≤ box L) :
    interaction (μ+ν) = interaction μ + interaction ν + 2*(∫ x, v μ x ∂ν) := by
  rw [interaction,add_v h k,integral_add_measure ((integrable_v h h).add (integrable_v k h))
    ((integrable_v h k).add (integrable_v k k))]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_v h h) (integrable_v k h),
    integral_add (integrable_v h k) (integrable_v k k),mixed_v k h,interaction,interaction]
  ring

lemma P_nonneg (h : μ ≤ box L) : 0 ≤ P μ :=
  integral_nonneg_of_ae ((ae_sector h).mono fun _ hx => hx.1)
lemma P_half (h : Half μ) : P μ ≤ 12*W μ := by
  rw [P,W,← integral_const_mul]
  apply integral_mono_ae (integrable_sector (half_cap h) continuous_id)
    (integrable_sector (half_cap h) (by fun_prop))
  filter_upwards [ae_cap h] with x hx
  have e := (weight_comparable (half_sector hx)).1
  rwa [min_eq_left (by linarith [hx.2] : x ≤ L-x)] at e

lemma P_split (h : μ ≤ box L) : P (left μ)+P (right μ) ≤ 12*W μ := by
  linarith only [P_half (left_cap h),P_half (right_half h),halves_W h]

lemma potential_P (h : μ ≤ box L) (hx : x ∈ sector) : v μ x ≤ P μ := by
  apply (v_major h hx).trans
  apply (mul_le_of_le_one_left (integral_nonneg_of_ae ((ae_sector h).mono
    fun _ hs => sin_nonneg hs)) (a_bounds hx).2).trans
  exact integral_mono_ae (integrable_sector h continuous_sin) (integrable_sector h continuous_id)
    ((ae_sector h).mono fun _ hs => sin_le hs.1)

lemma cross_bound (h : μ ≤ box L) (k : ν ≤ box L) :
    (∫ x, v (rev ν) x ∂μ) ≤ 2*P μ*P ν := by
  rw [mul_right_comm,show P μ = ∫ x, x ∂μ from rfl,← integral_const_mul]
  apply integral_mono_ae (integrable_v (rev_cap k) h) (integrable_sector h (by fun_prop))
  filter_upwards [ae_sector h] with x hx
  rw [rev_v]
  apply (v_major k (flip_mem hx)).trans
  rw [a_flip,mul_right_comm]
  have e : b x ≤ 2*x := by
    rw [b,div_le_iff₀ S_pos]
    linarith [sin_le hx.1,mul_le_mul_of_nonneg_left S_lower.le hx.1,hx.1]
  exact mul_le_mul e (integral_mono_ae (integrable_sector k continuous_sin)
    (integrable_sector k continuous_id) ((ae_sector k).mono fun _ hs => sin_le hs.1))
    (integral_nonneg_of_ae ((ae_sector k).mono fun _ hs => sin_nonneg hs))
    (by linarith [hx.1])

theorem halves_interaction (h : μ ≤ box L) :
    interaction μ ≤ interaction (left μ) + interaction (right μ) + 576*W μ^2 := by
  have a := half_cap (left_cap h)
  have b := half_cap (right_half h)
  have e := interaction_add a (rev_cap b)
  rw [halves,rev_interaction b,mixed_v a (rev_cap b)] at e
  have l := P_split h
  have c := P_nonneg a
  have d := P_nonneg b
  have m := mul_le_mul (show P (left μ) ≤ 12*W μ by linarith)
    (show P (right μ) ≤ 12*W μ by linarith) d (by linarith)
  linarith only [e,cross_bound a b,m]

lemma mass_side (h : μ ≤ box L) :
    |(∫ x, a x ∂μ) - mass (left μ)| ≤ 24*W μ ∧
    |(∫ x, b x ∂μ) - mass (right μ)| ≤ 24*W μ := by
  have est : ∀ {ν}, ν ≤ box L →
      |(∫ x, a x ∂ν) - mass ν| ≤ 2*P ν ∧ |∫ x, b x ∂ν| ≤ 2*P ν := by
    intro ν k
    have := cap_finite k
    have u := (integrable_sector k continuous_id).const_mul (2:ℝ)
    have r : mass ν = ∫ _ : ℝ, (1:ℝ) ∂ν := by rw [integral_const,smul_eq_mul,mul_one,mass]
    rw [r,← integral_sub (integrable_sector k continuous_a) (integrable_const _),P,
      ← integral_const_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    constructor
    · apply norm_integral_le_of_norm_le u
      filter_upwards [ae_sector k] with x hx
      rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (a_bounds hx).2)]
      exact (a_drop hx).2
    · apply norm_integral_le_of_norm_le u
      filter_upwards [ae_sector k] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (b_bounds hx).1,b,div_le_iff₀ S_pos,id_eq]
      linarith [sin_le hx.1,hx.1,mul_le_mul_of_nonneg_left S_lower.le hx.1]
  have l := half_cap (left_cap h)
  have r := half_cap (right_half h)
  have a₁ := integral_add_measure (integrable_sector l continuous_a)
    (integrable_sector (rev_cap r) continuous_a)
  have a₂ := integral_add_measure (integrable_sector l continuous_b)
    (integrable_sector (rev_cap r) continuous_b)
  rw [halves,rev_integral _ continuous_a] at a₁
  rw [halves,rev_integral _ continuous_b] at a₂
  simp only [a_flip,b_flip] at a₁ a₂
  obtain ⟨i,j⟩ := est l
  obtain ⟨u,v⟩ := est r
  rw [abs_le] at i j u v
  have b := P_split h
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma node_balance (h : μ ≤ box L) (l : ξ ≤ box L) (j : Join ξ μ) :
    |mass (left μ)-mass (right ξ)| ≤ 24*(W μ+W ξ) := by
  have a := (mass_side h).1
  have b := (mass_side l).2
  unfold Join at j
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end Reuleaux
