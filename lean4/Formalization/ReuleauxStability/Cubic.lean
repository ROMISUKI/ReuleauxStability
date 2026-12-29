import Formalization.ReuleauxStability.SplitFit
import Formalization.ReuleauxStability.SharpProfile

/-! §6. Explicit fourth-order remainder bounds in the sharp family. -/
noncomputable section
namespace Reuleaux
open Real Set

def beta : ℝ := (√2)^3 * gamma
lemma beta_pos : 0 < beta := mul_pos (by positivity) gamma_pos

lemma gamma_identity : 1-kappa*(1+kappa) = gamma := by
  have e : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have a : kappa = √3/3 := by
    rw [kappa_eq]
    field_simp
    linarith
  rw [a,gamma]
  linarith

variable {s : ℝ}

lemma height_taylor (p : 0 ≤ s) (b : s ≤ 1) :
    |capHeight s - s^2/2| ≤ s^4 := by
  have e := cos_bound (show |s| ≤ 1 by rwa [abs_of_nonneg p])
  rw [abs_of_nonneg p] at e
  rw [capHeight,show 1-cos s-s^2/2 = -(cos s-(1-s^2/2)) by ring,abs_neg]
  exact e.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

lemma small_sine (p : 0 ≤ s) (b : s ≤ 1) : 0 ≤ s - sin s ∧ s - sin s ≤ s^2 := by
  refine ⟨sub_nonneg.mpr (sin_le p),?_⟩
  linarith [sin_ge_sub_cube p,pow_le_pow_of_le_one p b (by decide : 2 ≤ 3),sq_nonneg s]

lemma trial_taylor (hs : s ∈ sector) (b : s ≤ 1) :
    |splitTrial s - (s^2/2 - (1+kappa)*s^3/2)| ≤ 4*s^4 := by
  have p := hs.1
  have n := sin_nonneg hs
  have e := capHeight_bounds hs
  have u := small_sine p b
  let R := a s-1+kappa*s+(s-sin s)+(1+kappa)*s*sin s
  have r : |R| ≤ 5*s^2 := by
    have l : 0 ≤ s*sin s := mul_nonneg p n
    have t : s*sin s ≤ s^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left (sin_le p) p
    have w := mul_le_of_le_one_left u.1 kappa_le
    unfold R
    rw [a_formula,show cos s = 1-capHeight s by unfold capHeight; ring]
    apply abs_le.mpr
    constructor
    · linarith [u.1,mul_nonneg kappa_pos.le u.1,mul_nonneg kappa_pos.le l,sq_nonneg s]
    · linarith [u.2,mul_le_of_le_one_left l kappa_le,capHeight_nonneg s,sq_nonneg s]
  have z := height_taylor p b
  have m : |a s * (capHeight s - s^2/2)| ≤ s^4 := by
    rw [abs_mul,abs_of_nonneg (a_bounds hs).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a_bounds hs).2).trans z
  have g : |s^2/2*R| ≤ 5*s^4/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2/2)]
    exact (mul_le_mul_of_nonneg_left r (by positivity)).trans_eq (by ring)
  have id : (splitTrial s - (s^2/2 - (1+kappa)*s^3/2))*(1+sin s) =
      a s * (capHeight s-s^2/2) + s^2/2*R := by
    rw [sub_mul,← trial_eq hs]
    unfold R
    ring
  have i := (abs_add_le ..).trans (add_le_add m g)
  rw [← id,abs_mul,abs_of_nonneg (show 0 ≤ 1+sin s by linarith)] at i
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ 1+sin s)).trans
    (i.trans (by linarith [show 0 ≤ s^4 by positivity]))

theorem split_area_expansion (hs : s ∈ sector) (b : s ≤ 1) :
    |excess (splitBody s)-(kappa*s^2-s^3)| ≤ 9*s^4 := by
  have p := hs.1
  have n := sin_nonneg hs
  have u := small_sine p b
  have m := mul_le_of_le_one_left (capHeight_nonneg s) kappa_le
  have l := mul_nonneg kappa_pos.le (capHeight_nonneg s)
  have t := (capHeight_bounds hs).2
  let R := kappa-sin s+kappa*capHeight s
  have r : |R| ≤ 3 := by
    unfold R
    exact abs_le.mpr ⟨by linarith [kappa_pos,sin_le_one s],
      by nlinarith [kappa_le]⟩
  have y : |(capHeight s-s^2/2)*R| ≤ s^4*3 := by
    rw [abs_mul]
    exact mul_le_mul (height_taylor p b) r (abs_nonneg _) (by positivity)
  have z : |s^2*(s-sin s+kappa*capHeight s)| ≤ 2*s^4 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg u.1 l))]
    linarith only [mul_le_mul_of_nonneg_left
      (show s-sin s+kappa*capHeight s ≤ 2*s^2 by linarith [u.2,sq_nonneg s]) (sq_nonneg s)]
  obtain ⟨i,j⟩ := abs_le.mp (split_excess hs)
  obtain ⟨y₁,y₂⟩ := abs_le.mp y
  obtain ⟨z₁,z₂⟩ := abs_le.mp z
  unfold R at y₁ y₂
  exact abs_le.mpr ⟨by linarith only [i,y₁,z₁],by linarith only [j,y₂,z₂]⟩

theorem split_distance_expansion : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sector, s ≤ 1 →
    |d (splitBody s)-(s^2/2-(1+kappa)*s^3/2)| ≤ C*s^4 := by
  obtain ⟨C,p,b⟩ := split_distance_estimate
  refine ⟨C+4,by positivity,fun s hs l => ?_⟩
  rw [add_mul C 4]
  exact (abs_sub_le _ (splitTrial s) _).trans (add_le_add (b _ hs l) (trial_taylor hs l))

theorem split_deficit_expansion : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sector, s ≤ 1 →
    |leading*d (splitBody s) - excess (splitBody s) - gamma*s^3| ≤ C*s^4 := by
  obtain ⟨C,p,b⟩ := split_distance_expansion
  refine ⟨leading*C+9,add_pos (mul_pos leading_pos p) (by norm_num),fun s hs l => ?_⟩
  have id : leading*d (splitBody s) - excess (splitBody s) - gamma*s^3 =
      leading*(d (splitBody s)-(s^2/2-(1+kappa)*s^3/2)) -
        (excess (splitBody s)-(kappa*s^2-s^3)) := by
    rw [leading_eq,← gamma_identity]; ring
  rw [id,add_mul (leading*C) 9,mul_assoc leading C]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos leading_pos]
  exact add_le_add (mul_le_mul_of_nonneg_left (b _ hs l) leading_pos.le)
    (split_area_expansion hs l)

end Reuleaux
