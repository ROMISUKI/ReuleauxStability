import Formalization.ReuleauxStability.SharpProfile

/-! Quantitative rigidity in the bounded two-layer problem. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory

lemma normalized_gap {m u v X Y : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m*(m+u+v) = 1) (hX : m+u ≤ X) (hY : m+v ≤ Y) :
    F m u v X Y + gamma/2*(1-m)^2 ≤ gamma := by
  let V := (m+u)+(m+v)
  let a := 2-√3
  let z := N (m+u) (m+v)
  let f := F m u v (m+u) (m+v)
  have ga : a = 3*gamma := by unfold a gamma; ring
  have hf : f ≤ gamma := (profile_bound hm hu hv he le_rfl le_rfl).1
  have ge := contract hm hu hv he hX hY
  have e : f = (V-z)/3-m*u*v := by
    unfold f F V z
    linarith only [congrArg (fun x => x*(u+v)) he]
  have hz : (V-a-z)*(V-a+z) = u*v-2*a*(V-2) := by
    unfold V z a
    linarith only [he,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      norm_sq (x:=m+u) (y:=m+v) (by positivity) (by positivity)]
  obtain ⟨i,j,k⟩ := bounds hm hu hv he
  change 2 ≤ V at i
  change 1 < 3*m*z at j
  change z ≤ V at k
  have vl : 0 ≤ V-a := by unfold a; linarith [sqrt_nonneg 3]
  have h₁ : 0 ≤ 3*m*(V-a+z)-1 := by linarith [mul_nonneg hm.le vl]
  have mn : m^2 ≤ 1 := by linarith [mul_nonneg hm.le hu,mul_nonneg hm.le hv]
  have mv : m*V = 1+m^2 := by unfold V; linarith
  have h₂ : m*(V-a+z) ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left k hm.le,mul_nonneg hm.le
      (show 0 ≤ a by linarith [gamma_pos])]
  have id : 3*(gamma-f)*(V-a+z) = 2*a*(V-2)+u*v*(3*m*(V-a+z)-1) := by
    rw [e,show gamma = a/3 by linarith]
    linarith only [hz]
  have y : 2*a*(V-2) ≤ 3*(gamma-f)*(V-a+z) := by
    rw [id]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu hv) h₁)
  change F m u v X Y ≤ f at ge
  rw [ga] at y h₂
  linarith only [ge,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hf),
    mul_le_mul_of_nonneg_left y hm.le,congrArg (fun x => gamma*x) mv]

lemma profile_gap {μ ν : Measure ℝ} {X Y : ℝ} (h : μ ≤ box X) (k : ν ≤ box Y)
    (hm : 0 < mass μ) (hk : mass ν = mass μ) :
    let p := √(P μ+P ν)
    objective μ ν X Y + gamma/2*p*(p-mass μ)^2 ≤ gamma*p^3 := by
  let m := mass μ
  let p := √(P μ+P ν)
  obtain ⟨u,hu,hX,pu,eu,_⟩ := bounded_layer h hm rfl
  obtain ⟨v,hv,hY,pv,ev,_⟩ := bounded_layer k hm hk
  have hp : 0 < p := (sharp_profile_cap h k hm hk).1
  have sq : p^2 = P μ+P ν := sq_sqrt (sqrt_pos.mp hp).le
  have e : m*(m+u+v) = p^2 := by unfold m; rw [sq,pu,pv]; ring
  have i : m/p*(m/p+u/p+v/p) = 1 := by field_simp; linarith only [e]
  have a : 0 < m := hm
  have g := normalized_gap (div_pos a hp) (div_nonneg hu hp.le) (div_nonneg hv hp.le) i
    (show m/p+u/p ≤ X/p by rw [← add_div]; exact div_le_div_of_nonneg_right hX hp.le)
    (show m/p+v/p ≤ Y/p by rw [← add_div]; exact div_le_div_of_nonneg_right hY hp.le)
  have y : (F (m/p) (u/p) (v/p) (X/p) (Y/p)+gamma/2*(1-m/p)^2)*p^3 =
      (m*p^2+m*(X*u+Y*v)/2-p^2*B X Y)+gamma/2*p*(p-m)^2 := by
    unfold F B
    rw [N_div _ _ hp]
    field_simp
    ring
  have le := mul_le_mul_of_nonneg_right g (pow_nonneg hp.le 3)
  rw [y] at le
  apply le_trans _ le
  apply add_le_add_left
  unfold objective m
  rw [sq]
  linarith only [eu,ev,congrArg (fun t => mass μ*t) pu,congrArg (fun t => mass μ*t) pv]

end Reuleaux
