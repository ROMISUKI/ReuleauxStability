import Formalization.ReuleauxStability.RetainedFit
import Formalization.ReuleauxStability.LayerEndpoint

/-! §5, lines 641–653. The extra data are submeasures of the discarded
parts in the three sectors. The third sector need not have zero weight. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

structure Retained (A : Body) (R : ℝ) (α ν β : Measure ℝ) : Prop where
  first : α ≤ outside (μ₀ A) (R*layerScale A)
  second : β ≤ outside (incident A) (R*layerScale A)
  third : ν ≤ μ₁ A
  size : W α+W β+W ν ≤ kappa/(4*S)*layerScale A^3

def retainedQuotient (A : Body) (R : ℝ) (α ν β : Measure ℝ) :=
  let μ := core (μ₀ A) (R*layerScale A)
  let ξ := core (incident A) (R*layerScale A)
  (leading*D (v (μ+α)) (v ν) (v (rev (ξ+β))) - (W μ+W ξ))/layerScale A^3

variable {A : Body} {μ ν α β : Measure ℝ} {s t δ R : ℝ}

lemma retain_part (u : 0 < t)
    (e : t ≤ tailWeight A (R*layerScale A)) (b : t ≤ kappa/(4*S)*layerScale A^3) :
    ∃ α ν β, Retained A R α ν β ∧ W α+W β+W ν = t := by
  let d := R*layerScale A
  let r := t/tailWeight A d
  have p := u.trans_le e
  have i : 0 ≤ r := div_nonneg u.le p.le
  have j : r ≤ 1 := (div_le_one p).mpr e
  let f := fun μ : Measure ℝ => ENNReal.ofReal r • μ
  have h (μ : Measure ℝ) : f μ ≤ μ := by
    intro U
    unfold f
    rw [smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr j)
  have a (μ : Measure ℝ) : W (f μ) = r*W μ := by
    unfold f W
    rw [integral_smul_measure,ENNReal.toReal_ofReal i,smul_eq_mul]
  have l : W (f (outside (μ₀ A) d))+W (f (outside (incident A) d))+W (f (μ₁ A)) = t := by
    rw [a,a,a,← mul_add,← mul_add,← tailWeight]
    exact div_mul_cancel₀ _ p.ne'
  exact ⟨_,_,_,⟨h _,h _,h _,l.trans_le b⟩,l⟩

private lemma kept_side (u : Window s δ) (p : 1 < R) (h : μ ≤ box L)
    (m : (1-δ/16)*s ≤ mass (core μ s)) (q : W (outside μ s) ≤ δ*s^2)
    (e : α ≤ outside μ (R*s)) (k : W α ≤ s^3/6) :
    RetainedSide (core μ (R*s)) α s δ R := by
  have i : core μ (R*s) ≤ box L := Measure.restrict_le_self.trans h
  have a := le_mul_of_one_le_left u.pos.le p.le
  refine ⟨i,?_,?_,e.trans (outside_cap h _),?_,k⟩
  · rw [core_core μ a]
    linarith only [m,mul_nonneg u.tol.le u.pos.le]
  · apply (E_le_W (outside_cap i _)).trans
    apply le_trans _ q
    have z := outside_cap h s
    exact integral_mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self _)
      ((ae_sector z).mono fun _ y => w_nonneg y) (integrable_sector z continuous_w)
  exact ae_mono e ((ae_restrict_mem measurableSet_Iic.compl).mono fun _ l => (lt_of_not_ge l).le)

lemma B_unit : 1/3-B 1 1 = -leading/2 := by
  rw [B,N,show (1:ℝ)^2+1*1+1^2=3 by norm_num,leading_eq,kappa_S,S_eq]
  ring

theorem retained_finite (w : UnitWidth A) (u : Window (layerScale A) δ) (p : 1 < R)
    (m : (1-δ/16)*layerScale A ≤ mass (core (μ₀ A) (layerScale A)))
    (n : (1-δ/16)*layerScale A ≤ mass (core (incident A) (layerScale A)))
    (e : Retained A R α ν β) :
    retainedQuotient A R α ν β ≤ 1/3-B 1 1+200*δ+
      (W α/layerScale A^3+W β/layerScale A^3)/R := by
  let s := layerScale A
  have l := u.tail w rfl m n
  have i : μ₀ A ≤ box L := w.defect_cap
  have j := incident_cap w
  have k : μ₁ A ≤ box L := (w.rotate _).defect_cap
  have z := e.third.trans k
  have a := W_nonneg (e.first.trans (outside_cap i _))
  have b := W_nonneg (e.second.trans (outside_cap j _))
  have c := W_nonneg z
  have v : W α+W β+W ν ≤ s^3/6 := by
    have f : kappa/(4*S) = 1/6 := by rw [kappa_S]; have := S_pos; field_simp; ring
    exact e.size.trans_eq (by rw [f]; unfold s; ring)
  have o := (tail_anti w (le_mul_of_one_le_left u.pos.le p.le)).trans l
  have y : s^2/2-δ*s^2 ≤ E (core (μ₀ A) (R*s))+E (core (incident A) (R*s)) := by
    rw [E,E,← mul_add,eq_sub_of_add_eq (tail_split w (R*s)),mul_sub,layer_total w]
    exact sub_le_sub_left ((mul_le_of_le_one_left (tail_nn w _) S_upper.le).trans o) _
  unfold tailWeight at l
  have f := kept_side u p i m (by linarith only [l,outside_nn j (layerScale A),W_nonneg k])
    e.first (by linarith only [v,b,c])
  have g := kept_side u p j n (by linarith only [l,outside_nn i (layerScale A),W_nonneg k])
    e.second (by linarith only [v,a,c])
  have d := mul_le_mul_of_nonneg_left
    (retained_fit u p f g y z (by linarith only [v,a,b])).bound leading_pos.le
  have h (μ : Measure ℝ) : leading*E μ = W μ := by rw [E,← mul_assoc,leading_mul,one_mul]
  rw [mul_add,mul_add,mul_sub,mul_add,h,h,← mul_div_assoc leading (E α+E β),mul_add leading (E α),
    h,h] at d
  dsimp only [retainedQuotient]
  rw [B_unit,← add_div,div_right_comm (W α+W β) (layerScale A^3),div_le_iff₀ (pow_pos u.pos 3),
    add_mul,div_mul_cancel₀ _ (pow_ne_zero 3 u.pos.ne')]
  linarith only [d,mul_le_mul_of_nonneg_right leading_le
    (mul_nonneg u.tol.le (pow_nonneg u.pos.le 3))]

end Reuleaux
