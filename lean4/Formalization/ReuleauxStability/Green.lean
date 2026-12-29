import Formalization.ReuleauxStability.Fit
import Formalization.ReuleauxStability.Quantile

/-! The Green representation with arbitrary sector measures `μ = q(s) ds`
dominated by Lebesgue measure, as in §2. No step-function restriction. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter Real

def v (μ : Measure ℝ) (x : ℝ) := ∫ s, G x s ∂μ
def W (μ : Measure ℝ) := ∫ s, w s ∂μ
def interaction (μ : Measure ℝ) := ∫ x, v μ x ∂μ
def M (μ ν ξ : Measure ℝ) := W μ + W ν + W ξ
def Q (μ ν ξ : Measure ℝ) := interaction μ + interaction ν + interaction ξ
def Join (μ ν : Measure ℝ) := (∫ x, b x ∂μ) = ∫ x, a x ∂ν
def Matched (μ ν ξ : Measure ℝ) := Join μ ν ∧ Join ν ξ ∧ Join ξ μ

variable {μ ν ξ : Measure ℝ} {x s : ℝ}

lemma ae_inner (h : μ ≤ box L) : ∀ᵐ x ∂μ, x ∈ innerSector := by
  apply ae_mono h
  rw [box,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

lemma ae_sector (h : μ ≤ box L) : ∀ᵐ x ∂μ, x ∈ sector :=
  (ae_inner h).mono (fun _ hx => Ioo_subset_Icc_self hx)

lemma integrable_sector {f : ℝ → ℝ} (h : μ ≤ box L) (c : Continuous f) : Integrable f μ :=
  (show Integrable f (box L) from (c.intervalIntegrable (μ := volume) 0 L).1).mono_measure h

lemma integrable_G (h : μ ≤ box L) (k : ν ≤ box L) :
    Integrable (fun z : ℝ × ℝ => G z.1 z.2) (μ.prod ν) := by
  apply Integrable.mono_measure _ (Measure.prod_mono h k)
  rw [box,Measure.prod_restrict]
  exact (continuous_G.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma integrable_v (h : μ ≤ box L) (k : ν ≤ box L) : Integrable (v μ) ν := by
  have := cap_finite h
  exact (integrable_G k h).integral_prod_left

theorem integral_v (h : μ ≤ box L) : (∫ x in (0:ℝ)..L, v μ x) = W μ := by
  have := cap_finite h
  rw [intervalIntegral.integral_of_le L_pos.le]
  unfold v W
  rw [integral_integral_swap (f := G) (integrable_G (le_refl (box L)) h)]
  apply integral_congr_ae
  filter_upwards [ae_sector h] with s hs
  rw [← intervalIntegral.integral_of_le L_pos.le]
  exact G_integral hs

lemma G_pos (hx : x ∈ innerSector) (hs : s ∈ innerSector) : 0 < G x s := by
  rcases le_total x s with e|e
  · rw [G_left e]
    exact mul_pos (sin_pos hx) (div_pos (sin_pos (flip_inner hs)) S_pos)
  · rw [G_right e]
    exact mul_pos (sin_pos hs) (div_pos (sin_pos (flip_inner hx)) S_pos)

lemma sector_integral_pos {f : ℝ → ℝ} (h : μ ≤ box L) (hne : μ ≠ 0)
    (hi : Integrable f μ) (hf : ∀ s ∈ innerSector, 0 < f s) : 0 < ∫ s, f s ∂μ := by
  have : NeZero μ := ⟨hne⟩
  have pos : ∀ᵐ s ∂μ, 0 < f s := (ae_inner h).mono hf
  have nn : 0 ≤ᵐ[μ] f := pos.mono fun _ e => e.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
  intro e
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp e.symm
  obtain ⟨x,hx,ex⟩ := (pos.and eq).exists
  exact hx.ne' ex

lemma W_nonneg (h : μ ≤ box L) : 0 ≤ W μ :=
  integral_nonneg_of_ae ((ae_sector h).mono fun _ hs => w_nonneg hs)
lemma W_pos (h : μ ≤ box L) (hne : μ ≠ 0) : 0 < W μ :=
  sector_integral_pos h hne (integrable_sector h continuous_w) fun _ hs => w_pos hs
lemma v_nonneg (h : μ ≤ box L) (hx : x ∈ sector) : 0 ≤ v μ x :=
  integral_nonneg_of_ae ((ae_sector h).mono fun _ hs => G_nonneg hx hs)
lemma v_pos (h : μ ≤ box L) (hne : μ ≠ 0) (hx : x ∈ innerSector) : 0 < v μ x :=
  sector_integral_pos h hne (integrable_sector h (by unfold G; fun_prop))
    (fun _ hs => G_pos hx hs)

lemma v_bound (h : μ ≤ box L) (hx : x ∈ sector) : v μ x ≤ (1+S)*W μ := by
  rw [v,W,← integral_const_mul]
  exact integral_mono_ae (integrable_sector h (by unfold G; fun_prop))
    (integrable_sector h (by fun_prop)) ((ae_sector h).mono fun _ hs => G_bound hx hs)

lemma v_major (h : μ ≤ box L) (hx : x ∈ sector) :
    v μ x ≤ a x * ∫ s, sin s ∂μ := by
  rw [v,← integral_const_mul]
  apply integral_mono_ae (integrable_sector h (by unfold G; fun_prop))
    (integrable_sector h (by fun_prop))
  filter_upwards [ae_sector h] with s hs
  rw [mul_comm]
  exact G_major hx hs

lemma integrated_fit (h : μ ≤ box L) : Fits (v μ) 0 0 (S*W μ) := by
  apply local_fit
  intro x hx
  have iw := integrable_sector h continuous_w
  have ig : Integrable (fun s => G x s) μ := integrable_sector h (by unfold G; fun_prop)
  rw [v,W,← integral_const_mul,← integral_const_mul,
    ← integral_sub ig ((iw.const_mul S).const_mul (A x))]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (iw.const_mul S)
  filter_upwards [ae_sector h] with s hs
  rw [Real.norm_eq_abs]
  exact G_residual hs hx

theorem green_fit (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    Fits (v μ) (v ν) (v ξ) (S*M μ ν ξ) := by
  simpa [M,mul_add] using
    (((integrated_fit h).add (integrated_fit k).rotate.rotate).add (integrated_fit l).rotate)

theorem green_bound (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    D (v μ) (v ν) (v ξ) ≤ S*M μ ν ξ := (green_fit h k l).bound

theorem threefold_bound (h : μ ≤ box L) :
    D (v μ) (v μ) (v μ) ≤ (1+S)*M μ μ μ/3 := by
  have i : Edge (v μ) 0 0 ((1+S)*W μ) := by
    intro x hx
    simpa [abs_of_nonneg (v_nonneg h hx)] using
      (show |v μ x| ≤ (1+S)*W μ by rw [abs_of_nonneg (v_nonneg h hx)]; exact v_bound h hx)
  have fit : Fits (v μ) (v μ) (v μ) ((1+S)*W μ) := ⟨0,0,0,i,i,i⟩
  exact fit.bound.trans_eq (by unfold M; ring)

lemma complementary_integral (h : μ ≤ box L) :
    W μ - interaction μ = ∫ x, v μ x ∂(box L - μ) := by
  have := cap_finite h
  have e := integral_add_measure (integrable_v h (Measure.sub_le (μ := box L) (ν := μ)))
    (integrable_v h h)
  rw [Measure.sub_add_cancel_of_le h,box,← intervalIntegral.integral_of_le L_pos.le,
    integral_v h] at e
  exact sub_eq_iff_eq_add.mpr e

lemma interaction_nonneg (h : μ ≤ box L) : 0 ≤ interaction μ :=
  integral_nonneg_of_ae ((ae_sector h).mono fun _ hx => v_nonneg h hx)
lemma interaction_le (h : μ ≤ box L) : interaction μ ≤ W μ := by
  rw [← sub_nonneg,complementary_integral h]
  exact integral_nonneg_of_ae ((ae_sector Measure.sub_le).mono fun _ hx => v_nonneg h hx)

lemma interaction_eq_iff (h : μ ≤ box L) :
    interaction μ = W μ ↔ μ = 0 ∨ μ = box L := by
  have := cap_finite h
  constructor
  · intro eq
    by_cases e : μ = 0
    · exact Or.inl e
    right
    by_contra ne
    have nc : box L - μ ≠ 0 := by
      intro ez
      have E := Measure.sub_add_cancel_of_le h
      rw [ez,zero_add] at E
      exact ne E
    have pos := sector_integral_pos Measure.sub_le nc (integrable_v h Measure.sub_le)
      (fun _ hx => v_pos h e hx)
    rw [← complementary_integral h,eq,sub_self] at pos
    exact lt_irrefl _ pos
  · rintro (rfl|rfl)
    · simp [interaction,W]
    · rw [← sub_eq_zero,← neg_sub,neg_eq_zero,complementary_integral h]
      simp

lemma join_zero (k : ν ≤ box L) (e : Join 0 ν) : ν = 0 := by
  by_contra ne
  have p := sector_integral_pos k ne (integrable_sector k continuous_a)
    (fun _ hx => div_pos (sin_pos (flip_inner hx)) S_pos)
  simp [Join] at e
  linarith

theorem green_equality (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) :
    0 ≤ M μ ν ξ - Q μ ν ξ ∧
    (M μ ν ξ - Q μ ν ξ = 0 ↔
      (μ = 0 ∧ ν = 0 ∧ ξ = 0) ∨ (μ = box L ∧ ν = box L ∧ ξ = box L)) := by
  have e₁ := interaction_le h
  have e₂ := interaction_le k
  have e₃ := interaction_le l
  unfold M Q
  refine ⟨by linarith,fun e => ?_,?_⟩
  · have zero : μ = 0 → μ = 0 ∧ ν = 0 ∧ ξ = 0 := by
      intro z
      have z' := join_zero k (z ▸ j.1)
      exact ⟨z,z',join_zero l (z' ▸ j.2.1)⟩
    rcases (interaction_eq_iff h).mp (by linarith) with u|u
    · exact Or.inl (zero u)
    rcases (interaction_eq_iff k).mp (by linarith) with o|o
    · have z := join_zero l (o ▸ j.2.1)
      exact Or.inl (zero (join_zero h (z ▸ j.2.2)))
    rcases (interaction_eq_iff l).mp (by linarith) with z|z
    · exact Or.inl (zero (join_zero h (z ▸ j.2.2)))
    exact Or.inr ⟨u,o,z⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · simp [interaction,W]
    · rw [(interaction_eq_iff h).mpr (Or.inr rfl),sub_self]

end Reuleaux
