import Formalization.ReuleauxStability.LayerMoments

/-! Saturation of a half-sector. The missing mass and the excess mass
are controlled separately, as is the first moment beyond the strip. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory

variable {μ α β : Measure ℝ} {s : ℝ}

def core (μ : Measure ℝ) (s : ℝ) := μ.restrict (Iic s)
def outside (μ : Measure ℝ) (s : ℝ) := μ.restrict (Iic s)ᶜ

lemma cut_at (h : Half μ) (p : s ∈ halfSector) :
    Cut μ (core μ s) (outside μ s) s :=
  ⟨h,p,cap_restrict (half_cap h) s,Measure.restrict_le_self.trans h,
    (ae_restrict_mem measurableSet_Iic.compl).mono fun _ hx => (lt_of_not_ge hx).le,
    Measure.restrict_add_restrict_compl measurableSet_Iic⟩

lemma first_lower (h : μ ≤ box L) : mass μ ^ 2 / 2 ≤ P μ := by
  rcases (show 0 ≤ mass μ from measureReal_nonneg).eq_or_lt with e|e
  · rw [← e]; simpa using P_nonneg h
  obtain ⟨u,p,_,q,_⟩ := bounded_layer h e rfl
  exact (le_add_of_nonneg_right (mul_nonneg e.le p)).trans_eq q.symm

lemma Cut.outer_moment (c : Cut μ α β s) :
    s*mass β + mass β^2/2 ≤ P β := by
  let f := fun x => x-s
  have i := half_cap c.outer
  have k : β.map f ≤ box L := by
    have v : β.map f ≤ volume := (Measure.map_mono (i.trans Measure.restrict_le_self)
      (show Measurable f by unfold f; fun_prop)).trans_eq
        (by simp only [f,sub_eq_add_neg,map_add_right_eq_self])
    have w : ∀ᵐ x ∂β.map f, x ∈ Icc 0 L := by
      apply (ae_map_iff (show AEMeasurable f β by unfold f; fun_prop)
        (p := fun x => x ∈ Icc 0 L) measurableSet_Icc).mpr
      filter_upwards [c.beyond,ae_sector i] with x hx a
      exact ⟨sub_nonneg.mpr hx,sub_le_self _ c.inside.1 |>.trans a.2⟩
    rw [box,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (Measure.restrict_eq_self_of_ae_mem w).symm.le.trans (Measure.restrict_mono_measure v _)
  have := cap_finite i
  have e := first_lower k
  have m : mass (β.map f) = mass β := by
    rw [mass,mass,measureReal_def,measureReal_def,Measure.map_apply (by unfold f; fun_prop)
      MeasurableSet.univ,preimage_univ]
  rw [m,P,integral_map (by unfold f; fun_prop) (by fun_prop)] at e
  change mass β^2/2 ≤ ∫ x, x-s ∂β at e
  have t : Integrable (fun x => x) β := integrable_sector i continuous_id
  rw [integral_sub t (integrable_const _),integral_const,smul_eq_mul,← mass,← P] at e
  linarith

lemma kappa_half : 1/2 ≤ kappa := by
  rw [kappa,le_div_iff₀ (by linarith [S_pos])]
  linarith [S_upper]

lemma outer_cost {x : ℝ} (p : s ∈ halfSector) (hx : x ∈ halfSector) (a : s ≤ x) :
    kappa*s+(x-s)/24 ≤ w x+24*s*x := by
  rcases le_total x (24*s) with t|t
  · have e := weight_lower (half_sector hx) le_rfl
    by_cases q : 1/2 ≤ x
    · have z := (weight_comparable (half_sector hx)).1
      rw [min_eq_left (by linarith [hx.2] : x ≤ L-x)] at z
      linarith only [z,hx.1,mul_le_of_le_one_left p.1 kappa_le,
        mul_le_mul_of_nonneg_left q p.1,p.1]
    linarith only [e,mul_le_mul_of_nonneg_left t hx.1,
      mul_le_mul_of_nonneg_right (le_of_not_ge q) (sq_nonneg x),
      mul_le_mul_of_nonneg_right kappa_half (sub_nonneg.mpr a),a]
  · have z := (weight_comparable (half_sector hx)).1
    rw [min_eq_left (by linarith [hx.2] : x ≤ L-x)] at z
    linarith only [t,z,p.1,mul_le_of_le_one_left p.1 kappa_le,mul_nonneg p.1 hx.1]

def allowance (μ : Measure ℝ) (s : ℝ) :=
  W μ+24*s*P μ-kappa*s*mass μ+kappa*s^2/2

lemma Cut.slack (c : Cut μ α β s) (p : s ≤ 1/8) :
    kappa*(P α-s*mass α+s^2/2)+(P β-s*mass β)/24 ≤ allowance μ s := by
  have i := half_cap c.outer
  have := cap_finite i
  have j : Integrable (fun x => x) β := integrable_sector i continuous_id
  have r : Integrable (fun x => (x-s)/24) β := (j.sub (integrable_const _)).div_const _
  have w : kappa*s*mass β+(P β-s*mass β)/24 ≤ W β+24*s*P β := by
    have q := integral_mono_ae ((integrable_const (kappa*s)).add r)
      ((integrable_sector i continuous_w).add (j.const_mul (24*s)))
      (show ∀ᵐ x ∂β, kappa*s+(x-s)/24 ≤ w x+24*s*x from
        ((ae_cap c.outer).and c.beyond).mono fun _ h => outer_cost c.inside h.1 h.2)
    simp only [Pi.add_apply] at q
    rw [integral_add (integrable_const _) r,
      integral_add (integrable_sector i continuous_w) (j.const_mul _),
      integral_div,integral_sub j (integrable_const _),integral_const,integral_const,
      smul_eq_mul,smul_eq_mul,← mass,← P,integral_const_mul,← P,← W] at q
    linarith only [q]
  have b : kappa*P α ≤ W α+24*s*P α := by
    have l : J α ≤ s*P α := by
      rw [J,P,← integral_const_mul]
      apply integral_mono_ae (integrable_sector c.cap (by fun_prop))
        (integrable_sector c.cap (by fun_prop))
      filter_upwards [ae_cap c.core] with x hx
      rw [sq]; exact mul_le_mul_of_nonneg_right hx.2 hx.1
    linarith only [(c.weights le_rfl p).1,l,mul_nonneg c.inside.1 (P_nonneg c.cap),
      mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith [c.inside.1]) (P_nonneg c.cap)]
  rw [allowance,← c.P_eq,← c.W_eq,← c.mass_eq]
  linarith only [w,b]

def discrepancy (μ : Measure ℝ) (s : ℝ) := s-mass (core μ s)+mass (outside μ s)

lemma saturation (h : Half μ) (a : s ∈ halfSector) (p : s ≤ 1/8) :
    0 ≤ discrepancy μ s ∧ (discrepancy μ s)^2 ≤ 96*allowance μ s ∧
      |P μ-s^2/2| ≤ 24*allowance μ s+s*discrepancy μ s := by
  have c := cut_at h a
  have x := first_lower c.cap
  have y := c.outer_moment
  have b := c.slack p
  have m : 0 ≤ mass (outside μ s) := measureReal_nonneg
  have l : mass (core μ s) ≤ s := by
    rcases lt_or_ge 0 (mass (core μ s)) with i|i
    · exact mass_le_cap c.core i
    exact i.trans a.1
  have u : (s-mass (core μ s))^2/2 ≤ P (core μ s)-s*mass (core μ s)+s^2/2 := by
    linarith only [x]
  have i := mul_le_mul_of_nonneg_right kappa_half ((div_nonneg (sq_nonneg _) (by norm_num)).trans u)
  have z := sq_nonneg (s-mass (core μ s))
  have w := sq_nonneg (mass (outside μ s))
  unfold discrepancy
  refine ⟨add_nonneg (sub_nonneg.mpr l) m,?_,?_⟩
  · linarith only [i,b,u,y,z,w,sq_nonneg (s-mass (core μ s)-mass (outside μ s))]
  · rw [abs_le]
    constructor <;> linarith only [i,b,u,y,z,w,c.P_eq,mul_nonneg a.1 m,
      mul_nonneg a.1 (sub_nonneg.mpr l)]

end Reuleaux
