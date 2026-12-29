import Formalization.ReuleauxStability.Selection

/-! Loss, sine moments, and the weight of the omitted part of a strip.
The comparison for `I` also applies to the compactness argument. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter

variable {μ ν : Measure ℝ} {x t : ℝ}

lemma min_integrable (h : μ ≤ box L) : Integrable (fun z : ℝ × ℝ => min z.1 z.2) (μ.prod μ) := by
  apply Integrable.mono_measure _ (Measure.prod_mono h h)
  rw [box,Measure.prod_restrict]
  exact ((show Continuous (fun z : ℝ × ℝ => min z.1 z.2) by fun_prop).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma prod_sector (h : μ ≤ box L) : ∀ᵐ z ∂μ.prod μ, z.1 ∈ sector ∧ z.2 ∈ sector := by
  have := cap_finite h
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
    ((ae_sector h).mono fun _ a => (ae_sector h).mono fun _ b => ⟨a,b⟩)

lemma I_mono (l : μ ≤ ν) (h : ν ≤ box L) : I μ ≤ I ν := by
  have := cap_finite h
  have := cap_finite (l.trans h)
  exact integral_mono_measure (Measure.prod_mono l l)
    ((prod_sector h).mono fun _ z => le_min z.1.1 z.2.1) (min_integrable h)

lemma interaction_lower (h : μ ≤ box L) : I μ ≤ interaction μ+3*P μ^2 := by
  have := cap_finite h
  have i := integrable_sector h continuous_id
  have j : Integrable (fun z : ℝ × ℝ => z.1*z.2) (μ.prod μ) := i.mul_prod i
  have e : P μ^2 = ∫ z : ℝ × ℝ, z.1*z.2 ∂μ.prod μ := by
    rw [sq,P]
    exact (integral_prod_mul (μ:=μ) (ν:=μ) (fun x => x) (fun x => x)).symm
  unfold interaction v I
  rw [e,← integral_prod _ (integrable_G h h),← integral_const_mul,
    ← integral_add (integrable_G h h) (j.const_mul _)]
  apply integral_mono_ae (min_integrable h) ((integrable_G h h).add (j.const_mul _))
  filter_upwards [prod_sector h] with z hz
  obtain ⟨u,w⟩ := hz
  have p : min z.1 z.2 ∈ sector := ⟨le_min u.1 w.1,(min_le_left _ _).trans u.2⟩
  have q : max z.1 z.2 ∈ sector := ⟨u.1.trans (le_max_left ..),max_le u.2 w.2⟩
  have a := mul_le_mul_of_nonneg_right (a_drop q).2 (sin_nonneg p)
  have b := mul_le_mul_of_nonneg_left (sin_le p.1) q.1
  have c := mul_le_mul_of_nonneg_left (min_le_max : min z.1 z.2 ≤ max z.1 z.2) p.1
  have d := mul_le_mul_of_nonneg_right (p.2.trans L_small.le) (sq_nonneg (min z.1 z.2))
  simp only [Pi.add_apply,G]
  linarith only [a,b,c,d,sin_ge_sub_cube p.1,sq_nonneg (min z.1 z.2),min_mul_max z.1 z.2]

lemma interaction_mono (l : μ ≤ ν) (h : ν ≤ box L) : interaction μ ≤ interaction ν := by
  have a := l.trans h
  apply (integral_mono_measure l ((ae_sector h).mono fun _ x => v_nonneg a x)
    (integrable_v a h)).trans
  apply integral_mono_ae (integrable_v a h) (integrable_v h h)
  filter_upwards [ae_sector h] with x hx
  exact integral_mono_measure l ((ae_sector h).mono fun _ y => G_nonneg hx y)
    (integrable_sector h (by unfold G; fun_prop))

lemma sub_cap (l : μ ≤ ν) (h : ν ≤ box L) : ν-μ ≤ ν := by
  have := cap_finite (l.trans h)
  exact (le_add_of_nonneg_right (show 0 ≤ μ from bot_le)).trans_eq (Measure.sub_add_cancel_of_le l)

def height (μ : Measure ℝ) := ∫ x, capHeight x ∂μ
lemma sine_height (h : μ ≤ box L) : (∫ x, sin x ∂μ) = 2*S*(W μ+height μ) := by
  have c : Continuous capHeight := by unfold capHeight; fun_prop
  rw [W,height,← integral_add (integrable_sector h continuous_w) (integrable_sector h c),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [w,A_formula,capHeight]
  have := S_pos
  field_simp
  ring

lemma core_v (h : μ ≤ box L) (u : t ∈ sector) :
    a t*(2*S*(W (core μ t)+height (core μ t))) ≤ v μ t := by
  have c := cap_restrict h t
  have l : core μ t ≤ μ := Measure.restrict_le_self
  rw [← sine_height (l.trans h),← integral_const_mul]
  apply le_trans _ (integral_mono_measure l ((ae_sector h).mono fun _ y => G_nonneg u y)
    (integrable_sector h (by unfold G; fun_prop)))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_cap c] with x hx
  rw [G_right hx.2,mul_comm]

lemma box_cost (p : t ∈ halfSector) :
    kappa*t^2/2-2*t^3 ≤ W (box t) ∧ W (box t) ≤ kappa*t^2/2 := by
  have u := half_sector p
  have b := (abs_le.mp (height_taylor p.1 (by linarith [p.2,L_small]))).1
  rw [box_weight u]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b kappa_pos.le,
      mul_le_of_le_one_left (pow_nonneg p.1 4) kappa_le,
      pow_le_pow_of_le_one p.1 (show t ≤ 1 by linarith [p.2,L_small]) (by decide : 3 ≤ 4),
      sin_ge_sub_cube p.1,pow_nonneg p.1 3]
  · linarith only [sin_le p.1,mul_le_mul_of_nonneg_left (capHeight_bounds u).2 kappa_pos.le]

lemma box_height (p : t ∈ halfSector) :
    t^3/6-t^4 ≤ height (box t) ∧ height (box t) ≤ t^3/6 := by
  have h := box_cap (half_sector p)
  have e := integrable_sector h (show Continuous capHeight by unfold capHeight; fun_prop)
  have j : Integrable (fun x => x^2) (box t) := integrable_sector h (by fun_prop)
  have a : (∫ x, x^2/2 ∂box t) = t^3/6 := by
    rw [integral_div,← J,(box_moments p.1).2.2]; ring
  have b : (∫ _ : ℝ, t^3 ∂box t) = t^4 := by
    rw [integral_const,smul_eq_mul,← mass,mass_box p.1]; ring
  rw [← a,← b,height,← integral_sub (j.div_const _) (integrable_const _)]
  constructor
  · apply integral_mono_ae ((j.div_const _).sub (integrable_const _)) e
    filter_upwards [ae_cap (μ:=box t) le_rfl] with x hx
    simp only [Pi.sub_apply]
    have z : x ≤ 1 := by linarith [hx.2,p.2,L_small]
    linarith only [(abs_le.mp (height_taylor hx.1 z)).1,
      pow_le_pow_of_le_one hx.1 z (by decide : 3 ≤ 4),pow_le_pow_left₀ hx.1 hx.2 3]
  · exact integral_mono_ae e (j.div_const _)
      ((ae_sector h).mono fun _ y => (capHeight_bounds y).2)

lemma height_upper (h : μ ≤ box t) (p : t ∈ halfSector) : height μ ≤ t^3/6 :=
  (integral_mono_measure h (ae_of_all _ fun x => capHeight_nonneg x)
    (integrable_sector (box_cap (half_sector p)) (by unfold capHeight; fun_prop))).trans (box_height p).2

lemma missing_weight (h : μ ≤ box t) (p : t ∈ halfSector) :
    t^3/6-t^4-6*t*(W (box t)-W μ) ≤ height μ ∧
    t^3/3-t^4-36*t*(W (box t)-W μ) ≤ interaction μ := by
  let ν := box t-μ
  have b := box_cap (half_sector p)
  have := cap_finite h
  have l : ν ≤ box t := sub_cap h b
  have j := l.trans b
  have i := h.trans b
  have k : Half ν := l.trans (Measure.restrict_mono (Ioc_subset_Ioc le_rfl p.2) le_rfl)
  have e : ν+μ = box t := Measure.sub_add_cancel_of_le h
  have w := add_W j i
  rw [e] at w
  have c : Continuous capHeight := by unfold capHeight; fun_prop
  have z : height (box t) = height ν+height μ := by
    rw [← e]; exact integral_add_measure (integrable_sector j c) (integrable_sector i c)
  have y : height ν ≤ t/2*P ν := by
    rw [height,P,← integral_const_mul]
    apply integral_mono_ae (integrable_sector j c) (integrable_sector j (by fun_prop))
    filter_upwards [ae_cap l,ae_sector j] with x hx a
    linarith only [(capHeight_bounds a).2,mul_le_mul_of_nonneg_right hx.2 hx.1]
  have a := mul_le_mul_of_nonneg_left (P_half k) p.1
  have q := congrArg (fun x => t*x) w
  refine ⟨by linarith only [y,a,q,z,(box_height p).1],?_⟩
  have o := interaction_add j i
  rw [e] at o
  have f (σ : Measure ℝ) (d : σ ≤ box t) : (∫ x, v ν x ∂σ) ≤ t*P ν := by
    have := cap_finite d
    have m : mass σ ≤ t := by
      rcases lt_or_ge 0 (mass σ) with r|r
      · exact mass_le_cap d r
      exact r.trans p.1
    have g := integral_mono_ae (integrable_v j (d.trans b)) (integrable_const (P ν))
      ((ae_sector (d.trans b)).mono fun _ x => potential_P j x)
    rw [integral_const,smul_eq_mul,← mass] at g
    exact g.trans (mul_le_mul_of_nonneg_right m (P_nonneg j))
  have r := interaction_lower b
  rw [(box_moments p.1).1,(box_moments p.1).2.1] at r
  linarith only [o,r,q,a,show interaction ν ≤ t*P ν from f _ l,f _ h,pow_nonneg p.1 4]

lemma core_add (h : μ ≤ box L) (t : ℝ) : W (core μ t)+W (outside μ t) = W μ := by
  rw [core,outside,← add_W (Measure.restrict_le_self.trans h) (Measure.restrict_le_self.trans h),
    Measure.restrict_add_restrict_compl measurableSet_Iic]

lemma interaction_upper (h : μ ≤ box L) (p : t ∈ halfSector) (w : W μ ≤ t^2) :
    interaction μ ≤ t^3/3+32*t*W (outside μ t) := by
  have u : core μ t ≤ box t := cap_restrict h t
  have i : core μ t ≤ box L := Measure.restrict_le_self.trans h
  have j : outside μ t ≤ box L := Measure.restrict_le_self.trans h
  have e := interaction_add j i
  rw [add_comm (outside μ t),core,outside,Measure.restrict_add_restrict_compl measurableSet_Iic] at e
  have r := interaction_bound j (by linarith [core_add h t,W_nonneg i] : W (outside μ t) ≤ t^2)
  rw [sqrt_sq p.1] at r
  have a := (interaction_I i).trans (I_mono u (box_cap (half_sector p)))
  rw [(box_moments p.1).2.1] at a
  have := cap_finite i
  have b := integral_mono_ae (integrable_v j i) (integrable_const (2*W (outside μ t)))
    ((ae_sector i).mono fun _ x => (v_bound j x).trans
      (mul_le_mul_of_nonneg_right (by linarith [S_upper]) (W_nonneg j)))
  rw [integral_const,smul_eq_mul,← mass] at b
  have m : mass (core μ t) ≤ t := by
    rcases lt_or_ge 0 (mass (core μ t)) with q|q
    · exact mass_le_cap u q
    exact q.trans p.1
  unfold core outside at *
  linarith only [a,b,r,e,mul_le_mul_of_nonneg_right m (W_nonneg j)]

end Reuleaux
