import Mathlib

/-!
The normalized two-layer bound in quantile coordinates. Passing from densities
to quantiles, and the geometric reduction, are outside this file.
-/
namespace Reuleaux

noncomputable def N (x y : ℝ) := Real.sqrt (x^2 + x*y + y^2)

noncomputable def F (m u v X Y : ℝ) :=
  m + m * (X*u + Y*v)/2 - (X+Y)/6 - N X Y/3

lemma norm_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (N x y)^2 = x^2 + x*y + y^2 := by
  unfold N
  apply Real.sq_sqrt
  positivity

lemma support {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (2*x+y)*(X-x)+(x+2*y)*(Y-y) ≤ 2*N x y*(N X Y-N x y) := by
  have hn : 0 ≤ N x y := Real.sqrt_nonneg _
  have hN : 0 ≤ N X Y := Real.sqrt_nonneg _
  have e : (2*N x y*N X Y)^2 - ((2*x+y)*X + (x+2*y)*Y)^2 =
      3*(x*Y-y*X)^2 := by
    rw [mul_pow, mul_pow, norm_sq hx hy, norm_sq hX hY]
    ring
  have s : (2*x+y)*X + (x+2*y)*Y ≤ 2*N x y*N X Y := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
    nlinarith only [e, h', sq_nonneg (x*Y-y*X)]
  nlinarith only [s, norm_sq hx hy]

lemma bounds {m u v : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m*(m+u+v) = 1) :
    2 ≤ (m+u)+(m+v) ∧ 1 < 3*m*N (m+u) (m+v) ∧
      N (m+u) (m+v) ≤ (m+u)+(m+v) := by
  have h := norm_sq (x:=m+u) (y:=m+v) (by linarith) (by linarith)
  have h1 : 2 ≤ (m+u)+(m+v) := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith only [he, sq_nonneg (m-1)]
  have h2 : (m+u)+(m+v) ≤ 2*N (m+u) (m+v) := by
    have hn : 0 ≤ N (m+u) (m+v) := Real.sqrt_nonneg _
    nlinarith only [h, hn, h1, sq_nonneg ((m+u)-(m+v))]
  refine ⟨h1, ?_, ?_⟩
  · nlinarith only [he, mul_le_mul_of_nonneg_left h2 hm.le, sq_nonneg m]
  · nlinarith only [h1, h, show 0 ≤ (m+u)*(m+v) by positivity]

lemma contract {m u v X Y : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m*(m+u+v) = 1) (hX : m+u ≤ X) (hY : m+v ≤ Y) :
    F m u v X Y ≤ F m u v (m+u) (m+v) := by
  obtain ⟨_, hlo, hhi⟩ := bounds hm hu hv he
  have hm1 : 0 < m+u := by positivity
  have hm2 : 0 < m+v := by positivity
  have hn : 0 < N (m+u) (m+v) := by
    unfold N
    positivity
  have p : (3*m*u-1)*N (m+u) (m+v) ≤ 2*(m+u)+(m+v) := by
    nlinarith only [hhi, mul_lt_mul_of_pos_right hlo hm2, congrArg (fun z => z*N (m+u) (m+v)) he]
  have q : (3*m*v-1)*N (m+u) (m+v) ≤ (m+u)+2*(m+v) := by
    nlinarith only [hhi, mul_lt_mul_of_pos_right hlo hm1, congrArg (fun z => z*N (m+u) (m+v)) he]
  have s := support hm1.le hm2.le (hm1.le.trans hX) (hm2.le.trans hY)
  unfold F
  apply le_of_mul_le_mul_left _ hn
  nlinarith only [s, mul_le_mul_of_nonneg_right p (sub_nonneg.mpr hX),
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr hY)]

lemma endpoint {m u v : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m*(m+u+v) = 1)
    (h : (2-Real.sqrt 3)/3 ≤ F m u v (m+u) (m+v)) :
    m = 1 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hV, hlo, _⟩ := bounds hm hu hv he
  let V := (m+u)+(m+v)
  let a := 2-Real.sqrt 3
  let z := N (m+u) (m+v)
  have hr : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : 0 < a := by unfold a; nlinarith
  have hVa : 0 < V-a := by
    unfold V a
    linarith [show 0 < Real.sqrt 3 by positivity]
  have hid : F m u v (m+u) (m+v) = (V-z)/3 - m*u*v := by
    unfold F V z
    nlinarith only [congrArg (fun t => t*(u+v)) he]
  have hz : (V-a-z)*(V-a+z) = u*v-2*a*(V-2) := by
    unfold V z a
    nlinarith only [he, hr, norm_sq (x:=m+u) (y:=m+v) (by positivity) (by positivity)]
  have hz0 : 0 < z := by unfold z N; positivity
  have hprod : 3*m*(u*v) ≤ V-a-z := by
    have ht : a/3 ≤ F m u v (m+u) (m+v) := h
    linarith only [ht, hid, show m*u*v = m*(u*v) by ring]
  have hstrong : 1 < 3*m*(V-a+z) := by
    change 1 < 3*m*z at hlo
    nlinarith only [hlo, mul_pos hm hVa]
  have hclose : u*v*(3*m*(V-a+z)-1)+2*a*(V-2) ≤ 0 := by
    nlinarith only [hz, mul_le_mul_of_nonneg_right hprod (show 0 ≤ V-a+z by positivity)]
  have heq : V = 2 := by
    have h0 := mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr hstrong.le)
    have hV' : 2 ≤ V := hV
    nlinarith only [hclose, h0, hV', ha]
  unfold V at heq
  have hme : m = 1 := by
    nlinarith only [he, congrArg (fun t => m*t) heq, sq_nonneg (m-1)]
  exact ⟨hme, by linarith, by linarith⟩

theorem profile_bound {m u v X Y : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m*(m+u+v) = 1) (hX : m+u ≤ X) (hY : m+v ≤ Y) :
    F m u v X Y ≤ (2-Real.sqrt 3)/3 ∧
      (F m u v X Y = (2-Real.sqrt 3)/3 → m = 1 ∧ u = 0 ∧ v = 0) := by
  have h := contract hm hu hv he hX hY
  refine ⟨?_, fun eq => endpoint hm hu hv he (eq ▸ h : (2-Real.sqrt 3)/3 ≤ _)⟩
  by_contra! hbad
  obtain ⟨rfl, rfl, rfl⟩ := endpoint hm hu hv he (hbad.le.trans h)
  have s : F 1 0 0 (1+0) (1+0) = (2-Real.sqrt 3)/3 := by
    norm_num [F, N]
    ring
  exact (not_lt_of_ge (h.trans_eq s)) hbad

open MeasureTheory Set

noncomputable def energy (m : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..m, 2*(m-t)*(t+h t)+(t+h t)^2/2

lemma layer {m u X : ℝ} {h : ℝ → ℝ} (hm : 0 < m)
    (hh : MonotoneOn h (Icc 0 m))
    (hb : ∀ t ∈ Icc 0 m, 0 ≤ h t ∧ h t ≤ X-m)
    (hi : (∫ t in (0:ℝ)..m, h t) = m*u) :
    0 ≤ u ∧ m+u ≤ X ∧ energy m h ≤ m^3/2+(m+X/2)*m*u := by
  have intH : IntervalIntegrable h volume 0 m :=
    (show MonotoneOn h (uIcc 0 m) by rwa [uIcc_of_le hm.le]).intervalIntegrable
  have low := intervalIntegral.integral_mono_on hm.le
    (intervalIntegrable_const (c := (0:ℝ))) intH (fun t ht => (hb t ht).1)
  have high := intervalIntegral.integral_mono_on hm.le intH
    (intervalIntegrable_const (c := X-m)) (fun t ht => (hb t ht).2)
  rw [intervalIntegral.integral_const, hi, smul_eq_mul] at low high
  refine ⟨nonneg_of_mul_nonneg_right (by linarith only [low] : 0 ≤ m*u) hm,
    le_of_mul_le_mul_left (by nlinarith only [high]) hm, ?_⟩
  let r : ℝ → ℝ := fun t => t+h t
  have hr : MonotoneOn r (Icc 0 m) :=
    fun _ hx _ hy hxy => add_le_add hxy (hh hx hy hxy)
  have hsq : MonotoneOn (fun t => (r t)^2/2) (Icc 0 m) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hx.1 (hb x hx).1) (hr hx hy hxy) 2) (by norm_num)
  have ir : IntervalIntegrable r volume 0 m :=
    (show MonotoneOn r (uIcc 0 m) by rwa [uIcc_of_le hm.le]).intervalIntegrable
  have isq : IntervalIntegrable (fun t => (r t)^2/2) volume 0 m :=
    (show MonotoneOn (fun t => (r t)^2/2) (uIcc 0 m) by
      rwa [uIcc_of_le hm.le]).intervalIntegrable
  have ie : IntervalIntegrable (fun t => 2*(m-t)*r t+(r t)^2/2) volume 0 m :=
    (ir.continuousOn_mul (g:=fun t => 2*(m-t)) (by fun_prop)).add isq
  let y := h (m/2)
  have i₁ : IntervalIntegrable (fun t => (2*m-y)*t) volume 0 m :=
    (show Continuous (fun t => (2*m-y)*t) by fun_prop).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun t => (3/2:ℝ)*t^2) volume 0 m :=
    (show Continuous (fun t : ℝ => (3/2:ℝ)*t^2) by fun_prop).intervalIntegrable _ _
  have i₃ : IntervalIntegrable (fun _ => y*m/2) volume 0 m := intervalIntegrable_const
  have i₄ := intH.const_mul (m+X/2)
  have le := intervalIntegral.integral_mono_on hm.le ie (((i₁.sub i₂).add i₃).add i₄)
  have hh' : m/2 ∈ Icc 0 m := ⟨by linarith, by linarith⟩
  have hbound : energy m h ≤
      ∫ t in (0:ℝ)..m, (2*m-y)*t-(3/2:ℝ)*t^2+y*m/2+(m+X/2)*h t := by
    apply le
    intro t ht
    have hp : (m/2-t)*(h t-y) ≤ 0 := by
      rcases le_total t (m/2) with h₁|h₂
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁)
          (sub_nonpos.mpr (hh ht hh' h₁))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂)
          (sub_nonneg.mpr (hh hh' ht h₂))
    unfold r
    nlinarith only [hp, mul_le_mul_of_nonneg_left (hb t ht).2 (hb t ht).1]
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_add ((i₁.sub i₂).add i₃) i₄,
    intervalIntegral.integral_add (i₁.sub i₂) i₃, intervalIntegral.integral_sub i₁ i₂,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, hi]
  norm_num
  ring

theorem quantile_bound {m u v X Y : ℝ} {h g : ℝ → ℝ} (hm : 0 < m)
    (hh : MonotoneOn h (Icc 0 m)) (hg : MonotoneOn g (Icc 0 m))
    (hb : ∀ t ∈ Icc 0 m, 0 ≤ h t ∧ h t ≤ X-m)
    (gb : ∀ t ∈ Icc 0 m, 0 ≤ g t ∧ g t ≤ Y-m)
    (hi : (∫ t in (0:ℝ)..m, h t) = m*u) (gi : (∫ t in (0:ℝ)..m, g t) = m*v)
    (he : m*(m+u+v) = 1) :
    energy m h + energy m g - (X+Y)/6 - N X Y/3 ≤ (2-Real.sqrt 3)/3 ∧
    (energy m h + energy m g - (X+Y)/6 - N X Y/3 = (2-Real.sqrt 3)/3 →
      m = 1 ∧ u = 0 ∧ v = 0) := by
  obtain ⟨hu, hX, e₁⟩ := layer hm hh hb hi
  obtain ⟨hv, hY, e₂⟩ := layer hm hg gb gi
  have hF : energy m h + energy m g - (X+Y)/6 - N X Y/3 ≤ F m u v X Y := by
    unfold F
    nlinarith only [e₁,e₂,congrArg (fun t => t*m) he]
  obtain ⟨bound, eq⟩ := profile_bound hm hu hv he hX hY
  exact ⟨hF.trans bound, fun e => eq (le_antisymm bound (e ▸ hF))⟩

#check profile_bound
#print axioms profile_bound
#check quantile_bound
#print axioms quantile_bound
end Reuleaux
