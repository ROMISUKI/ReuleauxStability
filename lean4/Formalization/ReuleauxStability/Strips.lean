import Formalization.ReuleauxStability.Realization

/-! §6. Exact closure and Green data for the two long discrepancy
strips and their compensators. -/
noncomputable section
namespace Reuleaux
open Set Real MeasureTheory

def rightStrip (s : ℝ) : Measure ℝ := volume.restrict (Ioc (L-s) L)
def ends (s : ℝ) := box s + rightStrip s
def capHeight (s : ℝ) := 1-cos s
def compensate (s : ℝ) := L/2+arcsin (1/2-cos s)
def kappa : ℝ := 1/(2*S)

lemma kappa_pos : 0 < kappa := by unfold kappa; have := S_pos; positivity
lemma kappa_le : kappa ≤ 1 := by rw [kappa,div_le_iff₀ (by linarith [S_pos])]; linarith [S_lower]
lemma kappa_eq : kappa = 1/√3 := by rw [kappa,S_eq]; ring
lemma leading_eq : leading = 2*kappa := by rw [leading,kappa_eq]; ring

variable {s x : ℝ}

lemma capHeight_nonneg (s : ℝ) : 0 ≤ capHeight s := sub_nonneg.mpr (cos_le_one _)
lemma capHeight_bounds (hs : s ∈ sector) : s^2/4 ≤ capHeight s ∧ capHeight s ≤ s^2/2 := by
  have h := sin_ge_sub_cube (div_nonneg hs.1 (show (0:ℝ) ≤ 2 by norm_num))
  have e : capHeight s = 2*(sin (s/2))^2 := by
    unfold capHeight
    have q := cos_two_mul (s/2)
    rw [show 2*(s/2)=s by ring] at q
    linarith [sin_sq_add_cos_sq (s/2)]
  have q : (s/2)^2 ≤ 1 := by nlinarith [hs.1,hs.2,L_small]
  have r : 3*s/8 ≤ sin (s/2) := by
    linarith [mul_le_mul_of_nonneg_left q hs.1,hs.1]
  rw [e]
  constructor
  · nlinarith [pow_le_pow_left₀ (by linarith [hs.1]) r 2]
  · nlinarith [pow_le_pow_left₀ (by linarith [r,hs.1])
      (sin_le (show 0 ≤ s/2 by linarith [hs.1])) 2]

lemma box_cap (hs : s ∈ sector) : box s ≤ box L :=
  Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl
lemma right_cap (hs : s ∈ sector) : rightStrip s ≤ box L :=
  Measure.restrict_mono (Ioc_subset_Ioc (sub_nonneg.mpr hs.2) le_rfl) le_rfl
lemma ends_cap (hs : s ≤ L/2) : ends s ≤ box L := by
  have dis : Disjoint (Ioc (0:ℝ) s) (Ioc (L-s) L) := disjoint_left.mpr
    fun _ h k => by linarith [h.2,k.1]
  rw [ends,rightStrip,box,← Measure.restrict_union dis measurableSet_Ioc]
  exact Measure.restrict_mono (union_subset
    (Ioc_subset_Ioc le_rfl (by linarith [L_pos]))
    (Ioc_subset_Ioc (by linarith [L_pos]) le_rfl)) le_rfl

lemma right_integral (p : 0 ≤ s) (f : ℝ → ℝ) :
    (∫ t, f t ∂rightStrip s) = ∫ t, f (L-t) ∂box s := by
  rw [rightStrip,box,← intervalIntegral.integral_of_le p,
    intervalIntegral.integral_comp_sub_left,sub_zero,
    intervalIntegral.integral_of_le (by linarith : L-s ≤ L)]

lemma ends_integral (hs : s ∈ sector) {f : ℝ → ℝ} (c : Continuous f) :
    (∫ t, f t ∂ends s) = ∫ t, f t+f (L-t) ∂box s := by
  rw [ends,integral_add_measure (integrable_sector (box_cap hs) c)
    (integrable_sector (right_cap hs) c),right_integral hs.1,
    integral_add (integrable_sector (box_cap hs) c) (integrable_sector (box_cap hs) (by fun_prop))]

lemma integral_b (p : 0 ≤ s) : (∫ t, b t ∂box s) = capHeight s/S := by
  unfold b box
  rw [← intervalIntegral.integral_of_le p,intervalIntegral.integral_div,
    integral_sin,cos_zero,capHeight]

lemma integral_a (p : 0 ≤ s) : (∫ t, a t ∂box s) = sin s-kappa*capHeight s := by
  have e : a = fun t => cos t-b t/2 := by funext t; rw [cos_a]; ring
  rw [e,integral_sub ((continuous_cos.intervalIntegrable 0 s).1)
    (((continuous_b.div_const 2).intervalIntegrable 0 s).1),integral_div,integral_b p,
    ← intervalIntegral.integral_of_le p,integral_cos,sin_zero,kappa]
  ring

lemma box_weight (hs : s ∈ sector) :
    W (box s) = sin s - s + kappa*capHeight s := by
  have i := integrable_sector (box_cap hs) continuous_a
  have j := integrable_sector (box_cap hs) continuous_b
  have z : Integrable (fun x => a x+b x) (box s) := i.add j
  unfold W w A
  rw [integral_sub z (integrable_const _),integral_add i j,
    integral_a hs.1,integral_b hs.1,integral_const,smul_eq_mul,← mass,mass_box hs.1,kappa]
  ring

lemma box_weight_le (hs : s ∈ sector) : W (box s) ≤ s^2/2 := by
  rw [box_weight hs]
  linarith [sin_le hs.1,(capHeight_bounds hs).2,
    mul_le_of_le_one_left (capHeight_nonneg s) kappa_le]

lemma right_weight (p : 0 ≤ s) : W (rightStrip s) = W (box s) := by
  rw [W,right_integral p]
  simp only [w_flip,W]

lemma ends_weight (hs : s ∈ sector) : W (ends s) = 2*W (box s) := by
  rw [W,ends,integral_add_measure (integrable_sector (box_cap hs) continuous_w)
    (integrable_sector (right_cap hs) continuous_w),← W,← W,right_weight hs.1,two_mul]

lemma compensation (hs : s ∈ sector) :
    compensate s ∈ Icc 0 (L/2) ∧ (∫ t, A t ∂box (compensate s)) = capHeight s/S := by
  have q : 1/2 ≤ cos s := cos_L ▸ cos_le_cos_of_nonneg_of_le_pi hs.1
    (by linarith [L_half_pi,pi_pos]) hs.2
  have u : -(L/2) ≤ arcsin (1/2-cos s) := by
    have e : arcsin (sin (-(L/2))) = -(L/2) := arcsin_sin
      (by linarith [L_half_pi,pi_pos]) (by linarith [L_pos,pi_pos])
    apply e.symm.trans_le
    apply arcsin_le_arcsin
    rw [sin_neg,sin_half]
    linarith [cos_le_one s]
  have p : 0 ≤ compensate s := by unfold compensate; linarith
  refine ⟨⟨p,by unfold compensate; linarith [arcsin_nonpos.mpr (sub_nonpos.mpr q)]⟩,?_⟩
  apply mul_left_cancel₀ S_pos.ne'
  rw [mul_div_cancel₀ _ S_pos.ne',← integral_const_mul,box,
    ← intervalIntegral.integral_of_le p]
  simp_rw [A_cos]
  rw [intervalIntegral.integral_comp_sub_right,integral_cos,zero_sub,sin_neg,sin_half,
    compensate,add_sub_cancel_left,sin_arcsin (by linarith [cos_le_one s]) (by linarith),capHeight]
  ring

lemma comp_mem (hs : s ∈ sector) : compensate s ∈ sector :=
  ⟨(compensation hs).1.1,((compensation hs).1.2.trans (by linarith [L_pos]))⟩

lemma comp_bound (hs : s ∈ sector) : compensate s ≤ s^2 := by
  have c := comp_mem hs
  have e := (compensation hs).2
  rw [box,← intervalIntegral.integral_of_le c.1] at e
  have le := intervalIntegral.integral_mono_on c.1 (intervalIntegrable_const (c:=(1:ℝ)))
    (continuous_A.intervalIntegrable (μ:=volume) _ _) (fun x hx => A_lower ⟨hx.1,hx.2.trans c.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,e] at le
  apply le.trans
  rw [div_le_iff₀ S_pos]
  linarith [(capHeight_bounds hs).2,mul_le_mul_of_nonneg_left S_lower.le (sq_nonneg s),sq_nonneg s]

lemma strips_matched (hs : s ∈ sector) :
    Matched (box s) (ends (compensate s)) (rightStrip s) := by
  have c := comp_mem hs
  have a := ends_integral c continuous_a
  have d := ends_integral c continuous_b
  simp only [a_flip] at a
  simp only [b_flip,add_comm (b _)] at d
  change _ = ∫ t, A t ∂box (compensate s) at a d
  rw [(compensation hs).2] at a d
  unfold Matched Join
  rw [a,d,integral_b hs.1,right_integral hs.1,right_integral hs.1]
  simp only [a_flip,b_flip,integral_b hs.1,and_self]

lemma strips_body (s : ℝ) : ∃ K : Body, UnitWidth K ∧
    (s ∈ sector → Realizes K (box s) (ends (compensate s)) (rightStrip s)) := by
  by_cases hs : s ∈ sector
  · obtain ⟨K,h⟩ := green_realization (box_cap hs) (ends_cap (compensation hs).1.2)
      (right_cap hs) (strips_matched hs)
    exact ⟨K,h.1,fun _ => h⟩
  · exact ⟨triangle,triangle_width,fun h => (hs h).elim⟩

def splitBody (s : ℝ) := (strips_body s).choose
lemma split_width (s : ℝ) : UnitWidth (splitBody s) := (strips_body s).choose_spec.1
lemma split_data (hs : s ∈ sector) :
    Realizes (splitBody s) (box s) (ends (compensate s)) (rightStrip s) :=
  (strips_body s).choose_spec.2 hs

end Reuleaux
