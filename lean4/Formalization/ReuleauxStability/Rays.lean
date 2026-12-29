import Formalization.ReuleauxStability.Upper

/-! Converse Green construction. The two contact points on a pair of
antipodal arcs are represented by their projections onto a variable
normal. Their increments integrate against the two positive measures
`μ` and `box L - μ`. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace

def innerRay (μ : Measure ℝ) (t x : ℝ) :=
  harmonic vertex x + sin x * (∫ s, a s ∂μ) - ∫ s in (0:ℝ)..t, sin (x-s) ∂μ
def outerRay (μ : Measure ℝ) (t x : ℝ) := innerRay μ t x + cos (x-t)
def arcH (μ : Measure ℝ) (x : ℝ) := H x + v μ x

variable {μ ν ξ : Measure ℝ} {x u t : ℝ}

lemma sector_whole (h : μ ≤ box L) (f : ℝ → ℝ) :
    (∫ s, f s ∂μ) = ∫ s in (0:ℝ)..L, f s ∂μ := by
  rw [intervalIntegral.integral_of_le L_pos.le,
    Measure.restrict_eq_self_of_ae_mem ((ae_inner h).mono fun _ hx => Ioo_subset_Ioc_self hx)]

lemma green_difference (x s : ℝ) : sin x * a s - sin (x-s) = sin s * a x := by
  rw [sin_sub,sin_b x,sin_b s,cos_a,cos_a]
  ring

lemma inner_project (h : μ ≤ box L) (t : ℝ) : ∃ p : ℂ, ∀ x, harmonic p x = innerRay μ t x := by
  have := cap_finite h
  let p : ℂ := ⟨∫ s in (0:ℝ)..t, sin s ∂μ,(∫ s, a s ∂μ) - ∫ s in (0:ℝ)..t, cos s ∂μ⟩
  refine ⟨vertex+p,fun x => ?_⟩
  have c : Continuous (fun s => sin x * cos s) := by fun_prop
  have d : Continuous (fun s => cos x * sin s) := by fun_prop
  unfold innerRay harmonic
  rw [inner_add_right,normal_inner x p]
  simp_rw [sin_sub]
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [p]
  ring

lemma outer_project (h : μ ≤ box L) (t : ℝ) : ∃ p : ℂ, ∀ x, harmonic p x = outerRay μ t x := by
  obtain ⟨p,e⟩ := inner_project h t
  refine ⟨p+normal t,fun x => ?_⟩
  rw [outerRay,← e,harmonic,harmonic,inner_add_right,normal_dot,← cos_neg (t-x),neg_sub]

lemma innerRay_zero (μ : Measure ℝ) (x : ℝ) :
    innerRay μ 0 x = harmonic vertex x + sin x*(∫ s, a s ∂μ) := by simp [innerRay]

lemma innerRay_end (h : μ ≤ box L) (x : ℝ) :
    innerRay μ L x = harmonic vertex x + sin (L-x)*(∫ s, b s ∂μ) := by
  rw [innerRay,← sector_whole h,← integral_const_mul,← integral_const_mul,add_sub_assoc,
    ← integral_sub (integrable_sector h (by fun_prop)) (integrable_sector h (by fun_prop))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by dsimp only; rw [green_difference,a,b]; ring

lemma vertex_proj (x : ℝ) : harmonic vertex (x+2*L) = harmonic vertex x + cos (x-L) := by
  have e : harmonic vertex (x+2*L) = harmonic (vertex+normal L) x := by
    rw [harmonic,harmonic,inner_add_right,vertex,real_inner_smul_right,real_inner_smul_right,
      normal_dot,normal_dot,normal_dot,show L/2-(x+2*L) = -(x+π/2) by unfold L; ring,
      cos_neg,cos_add_pi_div_two,cos_sub,cos_sub,cos_L,cos_half,sin_half,
      show sin L = S from rfl,S_eq]
    have : 0 < √3 := by positivity
    field_simp
    linear_combination -sin x * sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [e,harmonic,harmonic,inner_add_right,normal_dot,← cos_neg (L-x),neg_sub]

lemma ray_join (h : μ ≤ box L) (j : Join μ ν) (x : ℝ) :
    outerRay μ L x = innerRay ν 0 (x+2*L) ∧
    innerRay μ L x = outerRay ν 0 (x+2*L) := by
  unfold Join at j
  rw [outerRay,outerRay,innerRay_end h,innerRay_zero,vertex_proj,j,sub_zero,
    show sin (x+2*L) = sin (L-x) by rw [show x+2*L=π-(L-x) by unfold L; ring,sin_pi_sub],
    show cos (x+2*L) = -cos (x-L) by rw [show x+2*L=x-L+π by unfold L; ring,cos_add_pi]]
  constructor <;> ring

lemma ray_diag (h : μ ≤ box L) (hx : x ∈ sector) :
    outerRay μ x x = arcH μ x ∧ innerRay μ x x = arcH μ x - 1 := by
  have := cap_finite h
  have c : Continuous (G x) := by unfold G; fun_prop
  have i : Continuous (fun s => sin x*a s) := by fun_prop
  have j : Continuous (fun s => sin (x-s)) := by fun_prop
  have l : EqOn (G x) (fun s => sin x*a s - sin (x-s)) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    intro s hs
    exact (G_right hs.2).trans (green_difference x s).symm
  have r : EqOn (G x) (fun s => sin x*a s) (uIcc x L) := by
    rw [uIcc_of_le hx.2]
    exact fun _ hs => G_left hs.1
  have e : v μ x = sin x*(∫ s, a s ∂μ) - ∫ s in (0:ℝ)..x, sin (x-s) ∂μ := by
    rw [v,sector_whole h,← integral_const_mul,sector_whole h,
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x)
        (c.intervalIntegrable x L),intervalIntegral.integral_congr l,intervalIntegral.integral_congr r,
      intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (i.intervalIntegrable 0 x)
        (i.intervalIntegrable x L)]
    ring
  rw [outerRay,innerRay,arcH,H_harmonic hx,e,sub_self,cos_zero]
  constructor <;> ring

lemma ray_increment (h : μ ≤ box L) (hu : u ∈ sector) (ht : t ∈ sector) (le : u ≤ t) (x : ℝ) :
    innerRay μ u x - innerRay μ t x = (∫ s in u..t, sin (x-s) ∂μ) ∧
    outerRay μ t x - outerRay μ u x = ∫ s in u..t, sin (x-s) ∂(box L-μ) := by
  have := cap_finite h
  have c : Continuous (fun s => sin (x-s)) := by fun_prop
  have e : innerRay μ u x - innerRay μ t x = ∫ s in u..t, sin (x-s) ∂μ := by
    rw [innerRay,innerRay,sub_sub_sub_cancel_left,
      intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  refine ⟨e,?_⟩
  have a : Integrable (fun s => sin (x-s)) ((box L-μ).restrict (Ioc u t)) :=
    (integrable_sector Measure.sub_le c).mono_measure Measure.restrict_le_self
  have b : Integrable (fun s => sin (x-s)) (μ.restrict (Ioc u t)) :=
    (integrable_sector h c).mono_measure Measure.restrict_le_self
  have f := integral_add_measure a b
  rw [← Measure.restrict_add,Measure.sub_add_cancel_of_le h,box,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hu.1 ht.2),
    ← intervalIntegral.integral_of_le le,intervalIntegral.integral_comp_sub_left sin,
    integral_sin] at f
  rw [intervalIntegral.integral_of_le le] at e
  rw [outerRay,outerRay,intervalIntegral.integral_of_le le]
  linarith

lemma rays_increase (h : μ ≤ box L) (hu : u ∈ sector) (ht : t ∈ sector)
    (le : u ≤ t) (l : t ≤ x) (r : x-u ≤ π) :
    innerRay μ t x ≤ innerRay μ u x ∧ outerRay μ u x ≤ outerRay μ t x := by
  obtain ⟨e,f⟩ := ray_increment h hu ht le x
  have pos : ∀ s ∈ Icc u t, 0 ≤ sin (x-s) := fun _ hs =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1])
  exact ⟨sub_nonneg.mp (e.ge.trans' (intervalIntegral.integral_nonneg le pos)),
    sub_nonneg.mp (f.ge.trans' (intervalIntegral.integral_nonneg le pos))⟩

lemma rays_decrease (h : μ ≤ box L) (hu : u ∈ sector) (ht : t ∈ sector)
    (le : u ≤ t) (l : x ≤ u) (r : t-x ≤ π) :
    innerRay μ u x ≤ innerRay μ t x ∧ outerRay μ t x ≤ outerRay μ u x := by
  obtain ⟨e,f⟩ := ray_increment h hu ht le x
  have neg : ∀ m : Measure ℝ, (∫ s in u..t, sin (x-s) ∂m) ≤ 0 := by
    intro m
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg le
    intro s hs
    rw [← sin_neg,neg_sub]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
  exact ⟨sub_nonpos.mp (e.trans_le (neg _)),sub_nonpos.mp (f.trans_le (neg _))⟩

end Reuleaux
