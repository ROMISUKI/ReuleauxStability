import Formalization.ReuleauxStability.Cuts
import Formalization.ReuleauxStability.Penalty

/-! Uniform control of the angular and linear moments, including the
second moment correction. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter

variable {μ α β : Measure ℝ} {x X ρ ε δ T U : ℝ}

lemma weight_lower (hx : x ∈ sector) (q : x ≤ ρ) :
    kappa*x-x^2/2-ρ^2*x ≤ w x := by
  have e : w x = kappa*sin x-capHeight x := by
    rw [w,A_formula,kappa,capHeight]; ring
  have l : x-sin x ≤ x^3 := by linarith [sin_ge_sub_cube hx.1,pow_nonneg hx.1 3]
  rw [e]
  linarith only [l,(capHeight_bounds hx).2,mul_le_of_le_one_left (sub_nonneg.mpr (sin_le hx.1))
    kappa_le,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 q 2) hx.1]

lemma Cut.weights (c : Cut μ α β X) (q : X ≤ ρ) (r : ρ ≤ 1/8) :
    kappa*P α-J α/2-ρ^2*P α ≤ W α ∧ P α ≤ 2*S*W μ+2*ρ*P α := by
  have a := c.cap
  have i : Integrable (fun x => x) α := integrable_sector a continuous_id
  have j : Integrable (fun x => x^2) α := integrable_sector a (by fun_prop)
  have e : kappa*P α-J α/2-ρ^2*P α ≤ W α := by
    have w₁ : Integrable (fun x => kappa*x-x^2/2) α := (i.const_mul _).sub (j.div_const _)
    rw [P,J,W,← integral_const_mul,← integral_div,← integral_const_mul,
      ← integral_sub (i.const_mul _) (j.div_const _),
      ← integral_sub w₁ (i.const_mul _)]
    apply integral_mono_ae (w₁.sub (i.const_mul _))
      (integrable_sector a continuous_w)
    filter_upwards [ae_cap c.core,ae_sector a] with x hx hs
    exact weight_lower hs (hx.2.trans q)
  have l : J α ≤ ρ*P α := by
    rw [J,P,← integral_const_mul]
    apply integral_mono_ae j (i.const_mul _)
    filter_upwards [ae_cap c.core] with x hx
    rw [sq]; exact mul_le_mul_of_nonneg_right (hx.2.trans q) hx.1
  have p := c.inside.1.trans q
  have b : kappa*P α ≤ W μ+ρ*P α := by
    linarith only [e,l,c.W_eq,W_nonneg (half_cap c.outer),mul_le_mul_of_nonneg_right
      (show ρ^2 ≤ ρ/2 by nlinarith) (P_nonneg a)]
  have u : 2*S*kappa = 1 := by rw [kappa,mul_one_div_cancel (by linarith [S_pos] : 2*S ≠ 0)]
  refine ⟨e,?_⟩
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*S by linarith [S_pos]),
    congrArg (fun y => y*P α) u,mul_le_of_le_one_left (mul_nonneg p (P_nonneg a)) S_upper.le]

lemma gamma_le : gamma ≤ 1 := by unfold gamma; linarith [sqrt_nonneg 3]

structure Scale (ε δ ρ : ℝ) : Prop where
  pos : 0 < ε
  tol : 0 < δ
  depth : 0 ≤ ρ
  small : ρ ≤ 1/8
  shallow : ρ ≤ δ
  quad : ρ^2 ≤ δ*ε
  margin : 200*ρ ≤ δ^2
  spare : 400*ε ≤ δ
  width : 12*ε ≤ ρ*δ

open scoped Topology in
theorem scale_exists (h : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ρ, Scale ε δ ρ := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let c := 12/δ
  have p : 0 < c := by unfold c; positivity
  have u := (tendsto_const_nhds (x:=c)).mul t
  rw [mul_zero] at u
  filter_upwards [self_mem_nhdsWithin,u.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    u.eventually (Iio_mem_nhds h),u.eventually (Iio_mem_nhds (show 0 < δ^2/200 by positivity)),
    Ioo_mem_nhdsGT (show 0 < δ/400 by positivity),
    Ioo_mem_nhdsGT (show 0 < δ/c^2 by positivity)] with ε he a b d e f
  have z : 0 < ε := he
  refine ⟨c*ε,z,h,by positivity,le_of_lt a,le_of_lt b,?_,?_,by linarith [e.2],?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp f.2).le z.le]
  · change c*ε < δ^2/200 at d; linarith
  · unfold c; exact le_of_eq (by field_simp)

lemma Scale.volume {C : ℝ} (h : Scale ε δ ρ) (i : 0 ≤ C) (j : C ≤ 1)
    (p : 0 ≤ T) (a : T ≤ 12*ε^2)
    (w : T ≤ U+2*ρ*T) (b : U ≤ ε^2) :
    C*(max ε (√T))*T ≤ C*ε*U+312*δ*ε^3 := by
  have e := h.pos
  have m := h.depth
  have d := h.tol
  have z : T ≤ U+24*ρ*ε^2 := by linarith only [w,mul_le_mul_of_nonneg_left a m]
  have y : √T ≤ ε+24*ρ*ε := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith [sq_nonneg (24*ρ*ε),mul_nonneg m (sq_nonneg ε)]⟩
  have y' : max ε (√T) ≤ ε+24*ρ*ε := max_le (le_add_of_nonneg_right (by positivity)) y
  have r : max ε (√T)*T ≤ ε*U+312*δ*ε^3 := by
    linarith only [mul_le_mul_of_nonneg_left y' p,mul_le_mul_of_nonneg_right z e.le,
      mul_le_mul_of_nonneg_right a (mul_nonneg m e.le),
      mul_le_mul_of_nonneg_right h.shallow (show 0 ≤ ε^3 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left r i,
    mul_le_of_le_one_left (show 0 ≤ δ*ε^3 by positivity) j]

lemma Scale.errors (h : Scale ε δ ρ) (a : T ≤ 12*ε^2) :
    21*ρ^2*T ≤ 252*δ*ε^3 := by
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg ρ),
    mul_le_mul_of_nonneg_right h.quad (sq_nonneg ε)]

lemma Cut.size (c : Cut μ α β X) (h : Scale ε δ ρ) (a : P μ ≤ 12*ε^2)
    (m : δ*ε ≤ mass α) (l : δ*ε ≤ mass β) (w : T ≤ 12*ε^2) :
    0 < X ∧ X ≤ ρ ∧ 8*ρ*T ≤ P α ∧ 32*T ≤ mass β := by
  have e := h.pos
  have d := h.tol
  have b := (mul_pos d e).trans_le m
  obtain ⟨u,p,_,q,_⟩ := bounded_layer c.core b rfl
  refine ⟨b.trans_le (mass_le_cap c.core b),?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos d e)
    linarith only [mul_le_mul_of_nonneg_left l c.inside.1,c.endpoint,a,
      mul_le_mul_of_nonneg_right h.width e.le]
  · linarith only [q,mul_nonneg b.le p,pow_le_pow_left₀ (mul_nonneg d.le e.le) m 2,
      mul_le_mul_of_nonneg_left w h.depth,mul_le_mul_of_nonneg_right h.margin (sq_nonneg ε),
      mul_nonneg h.depth (sq_nonneg ε)]
  · linarith only [w,l,mul_le_mul_of_nonneg_right h.spare e.le,sq_nonneg ε]

end Reuleaux
