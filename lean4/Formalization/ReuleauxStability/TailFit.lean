import Formalization.ReuleauxStability.TailResidual

/-! Joint fit with a small change of the shared nodal value. The far
values are slightly decreased to accommodate the entire third sector. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real

structure Window (s δ : ℝ) : Prop where
  pos : 0 < s
  small : s ∈ halfSector
  tol : 0 < δ
  bound : δ ≤ 1/10000
  tiny : 1000*s ≤ δ^2

def farTrial (s δ : ℝ) := S*(s^2/2-4*δ*s^2)
def tailTrial (s δ : ℝ) := s^2/2-(1/2+100*δ)*s^3

variable {μ : Measure ℝ} {s δ x r t z N V B η : ℝ}

lemma Window.size (u : Window s δ) : s ≤ δ := by
  nlinarith [u.tiny,u.bound,u.tol]

lemma Window.rates (u : Window s δ) :
    s^2/3 ≤ farTrial s δ ∧ farTrial s δ ≤ 9/20*s^2 ∧
      s^2*49/100 ≤ tailTrial s δ ∧ tailTrial s δ ≤ s^2/2 := by
  have l := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have d := mul_nonneg u.tol.le (sq_nonneg s)
  have b := mul_le_mul_of_nonneg_right u.size (sq_nonneg s)
  have a : 0 ≤ s^2/2-4*δ*s^2 := by linarith
  unfold farTrial tailTrial
  have q := mul_le_mul_of_nonneg_right (show S ≤ 9/10 by nlinarith [S_sq]) a
  split_ands <;> linarith only [q,l,d,b,mul_le_mul_of_nonneg_right S_lower.le a,
    mul_le_mul_of_nonneg_right u.bound (pow_nonneg u.pos.le 3),pow_nonneg u.pos.le 3,
    mul_nonneg u.tol.le (pow_nonneg u.pos.le 3),sq_nonneg s]

lemma Window.slope (u : Window s δ) (hx : x ∈ sector)
    (p : 0 ≤ r) (b : r ≤ 2) (e : r*s ≤ x)
    (i : s^2/2-3*δ*s^2 ≤ V) (j : S*s^2/2-5*δ*s^2 ≤ B) :
    (1+kappa)*r*s^3/2-80*δ*s^3 ≤ (1-a x)*V+Reuleaux.b x*B := by
  have a₀ := u.pos
  have q := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have z := mul_le_mul_of_nonneg_right S_lower.le (sq_nonneg s)
  have v : 0 ≤ s^2/2-3*δ*s^2 := by linarith [sq_nonneg s]
  have w : 0 ≤ S*s^2/2-5*δ*s^2 := by linarith [sq_nonneg s]
  have h : r*s ∈ sector := ⟨by positivity,e.trans hx.2⟩
  have l : r*s ≤ 2*s := mul_le_mul_of_nonneg_right b a₀.le
  obtain ⟨g,f,k⟩ := sine_approx h l (by linarith [u.size,u.bound])
  have m := mul_le_mul (sub_le_sub_left (a_anti h hx e) 1) i v
    (sub_nonneg.mpr (a_bounds hx).2)
  have n := mul_le_mul (show Reuleaux.b (r*s) ≤ Reuleaux.b x from
    div_le_div_of_nonneg_right (sin_mono h hx e) S_pos.le) j w (b_bounds hx).1
  have c := mul_le_mul_of_nonneg_right (show 1-a (r*s) ≤ 4*s by linarith [(a_drop h).2])
    (mul_nonneg u.tol.le (sq_nonneg s))
  have d := mul_le_mul_of_nonneg_right k (mul_nonneg u.tol.le (sq_nonneg s))
  linarith only [m,n,c,d,mul_le_mul_of_nonneg_right g (sq_nonneg s),
    mul_le_mul_of_nonneg_right f (mul_nonneg S_pos.le (sq_nonneg s)),
    congrArg (fun y => y*r*s^3) leading_mul,
    mul_le_mul_of_nonneg_right S_upper.le (pow_nonneg a₀.le 4),
    mul_le_mul_of_nonneg_right u.size (pow_nonneg a₀.le 3),
    mul_nonneg u.tol.le (pow_nonneg a₀.le 3)]

lemma kappa_S : kappa = 2*S/3 := by
  rw [kappa]
  have := S_pos
  field_simp
  linarith only [S_sq]

lemma Window.peak (u : Window s δ) (h : μ ≤ box L) (hx : x ∈ sector)
    (m : (1-δ/4)*s ≤ mass (core μ s)) (q : E (outside μ s) ≤ δ*s^2)
    (p : 0 ≤ N) (v : N ≤ δ*s^2) (n : 0 ≤ V) (e : E μ+V+N = s^2/2)
    (l : |z| ≤ s^3) (a : 0 < η) (b : η ≤ 1/4) (c : (1+2*η)*s ≤ t)
    (i : B ≤ η/2*s^3) (j : B ≤ η/4*W (outside μ t)) (k : 200*δ*s^3 ≤ z+N+B) :
    Reuleaux.v μ x-(Reuleaux.a x*(E μ-V+z)+Reuleaux.b x*farTrial s δ) ≤ tailTrial s δ := by
  have r := u.pos
  have d := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have y := mul_le_mul_of_nonneg_right u.size (sq_nonneg s)
  have w : E (core μ s)+E (outside μ s) = E μ := by unfold E; rw [← mul_add,core_add h]
  have l₁ := (abs_le.mp l).1
  have l₂ := (abs_le.mp l).2
  have eq : s^2/2 - (Reuleaux.v μ x-(Reuleaux.a x*(E μ-V+z)+Reuleaux.b x*farTrial s δ)) =
      N+(1-Reuleaux.a x)*V+Reuleaux.b x*(farTrial s δ-E μ)+saving μ x+Reuleaux.a x*z := by
    unfold saving A
    linarith only [e]
  rw [tailTrial]
  rcases le_total x ((1-δ)*s) with y₁|y₁
  · have f := saving_early h hx u.small u.tol (by linarith [u.bound]) y₁ m
    have le : E μ ≤ farTrial s δ := by linarith [core_cost h u.small,u.rates.1,sq_nonneg s]
    have zz : -s^3 ≤ Reuleaux.a x*z := by
      linarith only [mul_le_mul_of_nonneg_left l₁ (a_bounds hx).1,
        mul_le_of_le_one_left (pow_nonneg r.le 3) (a_bounds hx).2]
    linarith only [f,eq,p,zz,mul_nonneg (sub_nonneg.mpr (a_bounds hx).2) n,
      mul_nonneg (b_bounds hx).1 (sub_nonneg.mpr le),mul_le_mul_of_nonneg_right u.tiny (sq_nonneg s),
      mul_le_mul_of_nonneg_right u.bound (pow_nonneg r.le 3),pow_nonneg r.le 3]
  have v₁ : s^2/2-3*δ*s^2 ≤ V+E (core μ s)-z := by linarith
  have v₂ : S*s^2/2-5*δ*s^2 ≤ farTrial s δ-E (outside μ s) := by
    unfold farTrial
    linarith only [q,mul_le_of_le_one_left (mul_nonneg u.tol.le (sq_nonneg s)) S_upper.le]
  have g := saving_core h hx u.small
  have o := saving_split h s x
  have id := congrArg (fun t => t*s^3) kappa_S
  have f := congrArg (fun t => Reuleaux.b x*t) w
  have d₁ := mul_nonneg u.tol.le (pow_nonneg r.le 3)
  rcases le_total x ((1+η)*s) with y₂|y₂
  · have l₃ := u.slope hx (by linarith [u.bound]) (by linarith [u.tol]) y₁ v₁ v₂
    have m₁ := saving_distant h hx r.le a b c y₂
    have m₂ := saving_mono (outside_cap h s)
      (show outside μ t ≤ outside μ s from Measure.restrict_mono
        (compl_subset_compl.mpr (Iic_subset_Iic.mpr (by linarith [mul_nonneg a.le r.le]))) le_rfl) hx
    linarith only [eq,g,o,id,f,l₃,k,j,m₁,m₂,d₁,mul_le_of_le_one_left d₁ kappa_le]
  · have l₃ := u.slope hx (by linarith) (by linarith) y₂ v₁ v₂
    linarith only [eq,g,o,id,f,l₃,k,i,saving_nn (outside_cap h s) hx,d₁,
      mul_nonneg (mul_nonneg kappa_pos.le a.le) (pow_nonneg r.le 3)]

end Reuleaux
