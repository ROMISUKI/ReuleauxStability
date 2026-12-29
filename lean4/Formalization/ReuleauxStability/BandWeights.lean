import Formalization.ReuleauxStability.TwoInsertions
import Formalization.ReuleauxStability.AngularConcentration

/-! The two inserted intervals carry the first-order angular weights.
The weight of all displaced switches is quadratic in their total length. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

variable {P Q : InteriorNormal} {K : Body} {s t x y z u : ℝ} {μ ν ξ : Measure ℝ}

lemma angularGap_pos (m : P.angle ≠ Q.angle) : 0 < angularGap P.angle Q.angle := by
  apply lt_min (abs_pos.mpr (sub_ne_zero.mpr m))
  apply sub_pos.mpr
  exact abs_lt.mpr ⟨by linarith [P.angle_mem.1,Q.angle_mem.2],
    by linarith [P.angle_mem.2,Q.angle_mem.1]⟩

lemma gap_move (x y z : ℝ) : angularGap x y ≤ angularGap x z + |y-z| := by
  unfold angularGap short
  rcases min_choice |x-z| (π-|x-z|) with h|h
  · rw [h,abs_sub_comm y z]
    exact (min_le_left ..).trans (abs_sub_le ..)
  rw [h]
  exact (min_le_right ..).trans (by linarith only [abs_sub_le x y z])

lemma gap_triangle (a : x ∈ Icc 0 π) (b : y ∈ Icc 0 π) (c : z ∈ Icc 0 π) :
    angularGap x y ≤ angularGap z x + angularGap z y := by
  rcases min_choice |z-x| (π-|z-x|) with i|i
  · rw [gap_symm x y,show angularGap z x = _ from i,abs_sub_comm z x,gap_symm z y,add_comm]
    exact gap_move y x z
  rcases min_choice |z-y| (π-|z-y|) with j|j
  · rw [show angularGap z y = _ from j,abs_sub_comm z y,gap_symm z x]
    exact gap_move x y z
  rw [show angularGap z x = _ from i,show angularGap z y = _ from j]
  apply (min_le_left ..).trans
  have t := a.1
  have v := a.2
  have w := b.1
  have q := b.2
  have u := c.1
  have r := c.2
  rcases le_total x z with f|f <;> rcases le_total y z with g|g
    <;> simp only [abs_of_nonneg (sub_nonneg.mpr f),abs_of_nonpos (sub_nonpos.mpr f),
      abs_of_nonneg (sub_nonneg.mpr g),abs_of_nonpos (sub_nonpos.mpr g)]
    <;> apply abs_le.mpr <;> constructor <;> linarith

def sectorTest (μ ν ξ : Measure ℝ) (f : ℝ → ℝ) :=
  angleTest μ 0 f + angleTest ν L f + angleTest ξ (2*L) f

lemma sectorTest_one (μ ν ξ : Measure ℝ) :
    sectorTest μ ν ξ (fun _ => 1) = S*M μ ν ξ := by
  simp only [sectorTest,angleTest,one_mul,← E_integral]
  exact total_eq μ ν ξ

lemma InteriorNormal.test (P : InteriorNormal) (s : ℝ) (f : ℝ → ℝ) :
    sectorTest (P.part s 0) (P.part s 1) (P.part s 2) f =
      angleTest (band P.coord s) P.offset f := by
  have e (a : ℝ) : angleTest 0 a f = 0 := by simp [angleTest]
  rcases P with ⟨i,p,h⟩
  fin_cases i <;> simp [InteriorNormal.part,e,sectorTest,InteriorNormal.offset]

lemma InteriorNormal.part_cap (a : Inside P.coord s) (i : Fin 3) : P.part s i ≤ box L := by
  unfold InteriorNormal.part
  split
  · exact a.cap
  exact fun _ => bot_le

private lemma test_add (a : μ ≤ box L) (b : ν ≤ box L) (c : ξ ≤ box L)
    {f : ℝ → ℝ} (h : Continuous f) (z : ℝ) :
    angleTest (μ+ν+ξ) z f = angleTest μ z f + angleTest ν z f + angleTest ξ z f := by
  have i := integrable_sector a (show Continuous (fun x => f (z+x)*wt x) by fun_prop)
  have j := integrable_sector b (show Continuous (fun x => f (z+x)*wt x) by fun_prop)
  rw [angleTest,integral_add_measure (i.add_measure j) (integrable_sector c (by fun_prop)),
    integral_add_measure i j]
  rfl

lemma TwoInserted.tests (h : TwoInserted K P Q s t) (a : Inside P.coord s) (b : Inside Q.coord t)
    (l : 8*(s+t) < L) :
    ∃ μ ν ξ : Measure ℝ, μ ≤ box L ∧ ν ≤ box L ∧ ξ ≤ box L ∧
      M μ ν ξ ≤ 48*(s+t)^2 ∧ ∀ f : ℝ → ℝ, Continuous f →
      sectorTest (μ₀ K) (μ₁ K) (μ₂ K) f =
        angleTest (band P.coord s) P.offset f + angleTest (band Q.coord t) Q.offset f +
          sectorTest μ ν ξ f := by
  obtain ⟨_,_,x,y,z,i,j,k,c,d,e⟩ := h
  have l' : 2*(4*(s+t)) < L := by linarith
  obtain ⟨_,_,_,u,u'⟩ := pad_small i j l'
  obtain ⟨_,_,_,v,v'⟩ := pad_small j k l'
  obtain ⟨_,_,_,w,w'⟩ := pad_small k i l'
  refine ⟨_,_,_,u,v,w,by rw [M]; linarith only [u',v',w'],?_⟩
  intro f hf
  rw [c,d,e,← P.test,← Q.test]
  unfold sectorTest
  rw [test_add (InteriorNormal.part_cap a 0) (InteriorNormal.part_cap b 0) u hf,
    test_add (InteriorNormal.part_cap a 1) (InteriorNormal.part_cap b 1) v hf,
    test_add (InteriorNormal.part_cap a 2) (InteriorNormal.part_cap b 2) w hf]
  ring

private lemma gap_offset (a : μ ≤ box L) (b : z ∈ Icc 0 π) (c : u ∈ Icc 0 (2*L)) :
    angleTest μ u (angularGap z) ∈ Icc 0 (4*E μ) := by
  have e (x : ℝ) (hx : x ∈ sector) : angularGap z (u+x) ∈ Icc 0 π :=
    angularGap_bounds b ⟨add_nonneg c.1 hx.1,by linarith [c.2,hx.2,show π=3*L by unfold L; ring]⟩
  rw [angleTest,E_integral,← integral_const_mul]
  constructor
  · exact integral_nonneg_of_ae ((ae_sector a).mono fun _ hx =>
      mul_nonneg (e _ hx).1 (wt_nn hx))
  exact integral_mono_ae (integrable_sector a (by fun_prop)) (integrable_sector a (by fun_prop))
    ((ae_sector a).mono fun _ hx => mul_le_mul_of_nonneg_right ((e _ hx).2.trans pi_lt_four.le) (wt_nn hx))

lemma sectorTest_gap (a : μ ≤ box L) (b : ν ≤ box L) (c : ξ ≤ box L)
    (m : z ∈ Icc 0 π) :
    sectorTest μ ν ξ (angularGap z) ∈ Icc 0 (4*(S*M μ ν ξ)) := by
  have i := gap_offset a m (u:=0) ⟨le_rfl,by linarith [L_pos]⟩
  have j := gap_offset b m (u:=L) ⟨L_pos.le,by linarith [L_pos]⟩
  have k := gap_offset c m (u:=2*L) ⟨by linarith [L_pos],le_rfl⟩
  rw [sectorTest,← total_eq,total]
  exact ⟨add_nonneg (add_nonneg i.1 j.1) k.1,by linarith only [i.2,j.2,k.2]⟩

lemma band_gap (a : Inside P.coord s) (z : ℝ) :
    let e := E (band P.coord s)
    |angleTest (band P.coord s) P.offset (angularGap z) - angularGap z P.angle*e| ≤ s*e := by
  dsimp only
  have i := integrable_sector a.cap (show Continuous (fun x => angularGap z (P.offset+x)*wt x)
    by fun_prop)
  have j := (integrable_sector a.cap continuous_wt).const_mul (angularGap z P.angle)
  have k := (integrable_sector a.cap continuous_wt).const_mul s
  rw [angleTest,E_integral,← integral_const_mul,← integral_const_mul,
    ← integral_sub i j,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (i.sub j).norm k
  have q : ∀ᵐ x ∂band P.coord s, x ∈ Ioc (P.coord-s) (P.coord+s) :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [ae_sector a.cap,q] with x hx h
  rw [Real.norm_eq_abs,Pi.sub_apply,← sub_mul,abs_mul,abs_of_nonneg (wt_nn hx)]
  apply mul_le_mul_of_nonneg_right _ (wt_nn hx)
  have u := gap_move z (P.offset+x) P.angle
  have v := gap_move z P.angle (P.offset+x)
  rw [abs_sub_comm P.angle] at v
  have r : |P.offset+x-P.angle| ≤ s := by
    rw [InteriorNormal.angle,add_sub_add_left_eq_sub]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Reuleaux
