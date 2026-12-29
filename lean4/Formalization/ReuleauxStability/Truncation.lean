import Formalization.ReuleauxStability.LocalWeakStar
import Formalization.ReuleauxStability.TailWeight

/-! §5, equation `trunc`. First split the exact linear approximation
into the three adjacent pairs. Keep an arbitrary initial segment on
each side and charge the rest at the single-kernel rate. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {μ ν ξ : Measure ℝ} {R s : ℝ} {A : Body}

lemma Fits.subadd {f g h i j k : ℝ → ℝ} {x y : ℝ} (a : Fits f g h x) (b : Fits i j k y) :
    D (f+i) (g+j) (h+k) ≤ D f g h + D i j k := by
  rw [← sub_le_iff_le_add]
  apply a.lower
  intro r hr
  rw [sub_le_iff_le_add,add_comm r,← sub_le_iff_le_add]
  apply b.lower
  intro t ht
  rw [sub_le_iff_le_add,add_comm t]
  exact (hr.add ht).bound

def adjacentD (μ ν : Measure ℝ) := D (v μ) 0 (v (rev ν))

lemma adjacent_fit (h : μ ≤ box L) (k : ν ≤ box L) :
    Fits (v μ) 0 (v (rev ν)) (S*(W μ+W ν)) := by
  simpa only [zero_add,add_zero,rev_W,mul_add] using
    (integrated_fit h).add (integrated_fit (rev_cap k)).rotate

lemma fit_three_nodes (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    D (v μ) (v ν) (v ξ) ≤ adjacentD (left μ) (right ξ) + adjacentD (left ν) (right μ)
      + adjacentD (left ξ) (right ν) := by
  have a := adjacent_fit (half_cap (left_cap h)) (half_cap (right_half l))
  have b := (adjacent_fit (half_cap (left_cap k)) (half_cap (right_half h))).rotate.rotate
  have c := (adjacent_fit (half_cap (left_cap l)) (half_cap (right_half k))).rotate
  have q := ((a.add b).subadd c).trans (add_le_add_left (a.subadd b) _)
  simp only [add_zero,zero_add,halves_v h,add_comm (v (rev (right ξ))),halves_v l,halves_v k] at q
  unfold adjacentD
  rw [← D_cycle (v (left ν)) 0 _,← D_cycle 0 (v (rev (right μ))) _,
    ← D_cycle (v (left ξ)) 0 _]
  exact q

private lemma rev_split (μ : Measure ℝ) (t : ℝ) :
    rev (core μ t) + rev (outside μ t) = rev μ := by
  rw [rev,rev,rev,← Measure.map_add _ _ (by fun_prop),core,outside,
    Measure.restrict_add_restrict_compl measurableSet_Iic]

lemma adj_truncate (h : μ ≤ box L) (k : ν ≤ box L) (R : ℝ) :
    leading*adjacentD μ ν - (W μ+W ν) ≤
      leading*adjacentD (core μ R) (core ν R) - (W (core μ R)+W (core ν R)) := by
  have a : core μ R ≤ box L := Measure.restrict_le_self.trans h
  have b : core ν R ≤ box L := Measure.restrict_le_self.trans k
  have c := outside_cap h R
  have d := outside_cap k R
  have f := adjacent_fit c d
  have t := (adjacent_fit a b).subadd f
  have u : core μ R + outside μ R = μ :=
    Measure.restrict_add_restrict_compl measurableSet_Iic
  rw [← add_v a c,← add_v (rev_cap b) (rev_cap d),rev_split,add_zero,u] at t
  have i := mul_le_mul_of_nonneg_left (t.trans (add_le_add_right f.bound _)) leading_pos.le
  rw [mul_add,← mul_assoc,leading_mul,one_mul] at i
  unfold adjacentD
  linarith only [i,core_add h R,core_add k R]

lemma strip_nonpos (h : μ ≤ box L) (k : ν ≤ box L) (R : ℝ) (a : 0 < s) :
    stripQuotient μ ν R s ≤ 0 := by
  have t := (adjacent_fit (μ:=core μ (R*s)) (ν:=core ν (R*s))
    (Measure.restrict_le_self.trans h) (Measure.restrict_le_self.trans k)).bound
  have e := mul_le_mul_of_nonneg_left t leading_pos.le
  rw [← mul_assoc,leading_mul,one_mul] at e
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (pow_nonneg a.le 3)

def pairQuotient (A : Body) (i j : Fin 6) (R : ℝ) :=
  stripQuotient (six A i) (six A j) R (layerScale A)

theorem truncation_finite (w : UnitWidth A) (n : Nodes A) (p : 0 < layerScale A) (R : ℝ) :
    linearGain A ≤ loss A/layerScale A^3 +
      pairQuotient A 0 5 R + pairQuotient A 2 1 R + pairQuotient A 4 3 R := by
  obtain ⟨h,k,l,_⟩ := green_representation w n
  let t := R*layerScale A
  have a := adj_truncate (half_cap (left_cap h)) (half_cap (right_half l)) t
  have b := adj_truncate (half_cap (left_cap k)) (half_cap (right_half h)) t
  have c := adj_truncate (half_cap (left_cap l)) (half_cap (right_half k)) t
  have d := mul_le_mul_of_nonneg_left (fit_three_nodes h k l) leading_pos.le
  have e := (matched_slope w n).2.1
  rw [sectorMass,M] at e
  rw [linearGain,actual_D w n]
  simp only [pairQuotient,stripQuotient,← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg p.le 3)
  change leading*D _ _ _ - excess A ≤ loss A +
    (leading*adjacentD (core (left (μ₀ A)) t) (core (right (μ₂ A)) t) -
      (W (core (left (μ₀ A)) t)+W (core (right (μ₂ A)) t))) +
    (leading*adjacentD (core (left (μ₁ A)) t) (core (right (μ₀ A)) t) -
      (W (core (left (μ₁ A)) t)+W (core (right (μ₀ A)) t))) +
    (leading*adjacentD (core (left (μ₂ A)) t) (core (right (μ₁ A)) t) -
      (W (core (left (μ₂ A)) t)+W (core (right (μ₁ A)) t)))
  linarith only [a,b,c,d,e,halves_W h,halves_W k,halves_W l]

end Reuleaux
