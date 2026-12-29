import Formalization.ReuleauxStability.Directions
import Formalization.ReuleauxStability.GreenRecovery

/-! The three matching equations of §3 for simultaneous insertions.
A positive displacement at a node adds a left strip to the following
sector. A negative one adds a right strip to the preceding sector.
The part left after subtracting the identity is a contraction. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set
open scoped NNReal

variable {D₀ x y z : ℝ} {μ ν ξ : Measure ℝ}

def padding (x y : ℝ) := twoEnds (max x 0) (max (-y) 0)

lemma pad_bounds (h : |x| ≤ D₀) :
    max x 0 ∈ Icc 0 D₀ ∧ max (-x) 0 ∈ Icc 0 D₀ := by
  have p := (abs_nonneg _).trans h
  exact ⟨⟨le_max_right ..,max_le (abs_le.mp h).2 p⟩,
    ⟨le_max_right ..,max_le (by linarith [(abs_le.mp h).1]) p⟩⟩

lemma pad_small (h : |x| ≤ D₀) (k : |y| ≤ D₀) (l : 2*D₀ < L) :
    max x 0 ∈ sector ∧ max (-y) 0 ∈ sector ∧ max x 0 + max (-y) 0 < L ∧
    padding x y ≤ box L ∧ W (padding x y) ≤ D₀^2 := by
  have i := (pad_bounds h).1
  have j := (pad_bounds k).2
  have a : max x 0 ∈ sector := ⟨i.1,by linarith [i.2,j.1,j.2]⟩
  have b : max (-y) 0 ∈ sector := ⟨j.1,by linarith [j.2,i.1,i.2]⟩
  have c : max x 0 + max (-y) 0 < L := by linarith [i.2,j.2]
  refine ⟨a,b,c,twoEnds_cap a b c.le,?_⟩
  rw [padding,(twoEnds_integrals a b).2.2]
  linarith only [box_weight_le a,box_weight_le b,pow_le_pow_left₀ i.1 i.2 2,
    pow_le_pow_left₀ j.1 j.2 2]

private def clipped (d x : ℝ) := min (max x 0) d
private def nearLoss (x : ℝ) := x-nearWeight x

private lemma strip_lip {f : ℝ → ℝ} (c : Continuous f)
    (h : D₀ ∈ sector) (m : ∀ t ∈ Icc 0 D₀, |f t| ≤ 1/8)
    (u v : ℝ) :
    |(∫ t, f t ∂box (clipped D₀ u)) - (∫ t, f t ∂box (clipped D₀ v))| ≤ |u-v|/8 := by
  have q (w : ℝ) : clipped D₀ w ∈ Icc 0 D₀ :=
    ⟨le_min (le_max_right ..) h.1,min_le_right ..⟩
  have a {i j : ℝ} (p : i ∈ Icc 0 D₀) (r : j ∈ Icc 0 D₀) (b : j ≤ i) :
      |(∫ t, f t ∂box i) - (∫ t, f t ∂box j)| ≤ |i-j|/8 := by
    rw [box,box,← intervalIntegral.integral_of_le p.1,← intervalIntegral.integral_of_le r.1,
      intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _)
        (c.intervalIntegrable _ _),abs_of_nonneg (sub_nonneg.mpr b)]
    have g := intervalIntegral.integral_mono_on b (c.abs.intervalIntegrable (μ:=volume) _ _)
      (intervalIntegrable_const (c:=(1:ℝ)/8)) (fun t ht => m t ⟨r.1.trans ht.1,ht.2.trans p.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul] at g
    have e := intervalIntegral.abs_integral_le_integral_abs b (f:=f) (μ:=volume)
    linarith
  have t : |clipped D₀ u-clipped D₀ v| ≤ |u-v| :=
    (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_max_sub_max_le_abs _ _ _) (by simp))
  apply le_trans _ (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 8))
  rcases le_total (clipped D₀ v) (clipped D₀ u) with b|b
  · exact a (q u) (q v) b
  rw [abs_sub_comm,abs_sub_comm (clipped D₀ u)]
  exact a (q v) (q u) b

private def adjust (d m x y z : ℝ) :=
  m + nearLoss (clipped d y) - nearLoss (clipped d (-y)) +
    farWeight (clipped d x) - farWeight (clipped d (-z))

private lemma adjust_lip (h : D₀ ∈ sector) (s : D₀ ≤ 1/16)
    {x' y' z' r : ℝ} (a₁ : |x-x'| ≤ r) (a₂ : |y-y'| ≤ r) (a₃ : |z-z'| ≤ r) (m : ℝ) :
    |adjust D₀ m x y z-adjust D₀ m x' y' z'| ≤ 1/2*r := by
  have u {t : ℝ} (k : t ∈ Icc 0 D₀) : t ∈ sector := ⟨k.1,k.2.trans h.2⟩
  have i (v : ℝ) : 0 ≤ clipped D₀ v := le_min (le_max_right ..) h.1
  have l (v w : ℝ) : |nearLoss (clipped D₀ v)-nearLoss (clipped D₀ w)| ≤ |v-w|/8 := by
    have e (t : ℝ) : (∫ x, 1-a x ∂box (clipped D₀ t)) = nearLoss (clipped D₀ t) := by
      have k := box_cap (show clipped D₀ t ∈ sector from ⟨i _,(min_le_right ..).trans h.2⟩)
      rw [integral_sub (integrable_sector k continuous_const) (integrable_sector k continuous_a),
        integral_const,smul_eq_mul,mul_one,← mass,mass_box (i _),near_integral (i _),nearLoss]
    rw [← e,← e]
    apply strip_lip (by fun_prop) h
    intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr (a_bounds (u ht)).2)]
    linarith [ht.2,(a_drop (u ht)).2]
  have f (v w : ℝ) : |farWeight (clipped D₀ v)-farWeight (clipped D₀ w)| ≤ |v-w|/8 := by
    rw [farWeight,farWeight,← integral_b (i _),← integral_b (i _)]
    apply strip_lip continuous_b h
    intro t ht
    rw [abs_of_nonneg (b_bounds (u ht)).1,b,div_le_iff₀ S_pos]
    linarith [ht.2,sin_le ht.1,S_lower]
  have g := l (-y) (-y')
  have j := f (-z) (-z')
  rw [neg_sub_neg,abs_sub_comm y'] at g
  rw [neg_sub_neg,abs_sub_comm z'] at j
  unfold adjust
  obtain ⟨_,_⟩ := abs_le.mp g
  obtain ⟨_,_⟩ := abs_le.mp j
  obtain ⟨_,_⟩ := abs_le.mp (l y y')
  obtain ⟨_,_⟩ := abs_le.mp (f x x')
  apply abs_le.mpr
  constructor <;> linarith

private lemma shifts_fixed (h : D₀ ∈ sector) (s : D₀ ≤ 1/16)
    {i j k : ℝ} (a : |i| ≤ D₀/2) (b : |j| ≤ D₀/2) (c : |k| ≤ D₀/2) :
    ∃ x y z, |x| ≤ D₀ ∧ |y| ≤ D₀ ∧ |z| ≤ D₀ ∧
      adjust D₀ i z x y = x ∧ adjust D₀ j x y z = y ∧ adjust D₀ k y z x = z := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (adjust D₀ i p.2.2 p.1 p.2.1,adjust D₀ j p.1 p.2.1 p.2.2,adjust D₀ k p.2.1 p.2.2 p.1)
  have t : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    have e : dist p q ≤ dist p q := le_rfl
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq] at e
    obtain ⟨l,r⟩ := max_le_iff.mp e
    obtain ⟨v,w⟩ := max_le_iff.mp r
    simp only [F,Prod.dist_eq,Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact max_le (adjust_lip h s w l v i)
      (max_le (adjust_lip h s l v w j) (adjust_lip h s v w l k))
  have e : F 0 = (i,j,k) := by simp [F,adjust,clipped,min_eq_left h.1,nearLoss]
  have m := t.dist_fixedPoint_le 0
  rw [e] at m
  generalize eq : t.fixedPoint F = p at m
  have v := t.fixedPoint_isFixedPt.eq
  rw [eq] at v
  have r : dist (0:ℝ × ℝ × ℝ) p ≤ D₀ := by
    apply m.trans
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,zero_sub,abs_neg,
      NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/2)]
    linarith only [max_le a (max_le b c)]
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,zero_sub,abs_neg,max_le_iff] at r
  exact ⟨_,_,_,r.1,r.2.1,r.2.2,congrArg Prod.fst v,congrArg (fun p => p.2.1) v,
    congrArg (fun p => p.2.2) v⟩

/-- The bare insertions leave room for the three switch displacements. -/
structure Room (μ : Measure ℝ) (d : ℝ) : Prop where
  away : μ ≤ volume.restrict (Ioc d (L-d))
  size : mass μ ≤ d/2

lemma Room.cap (u : Room μ D₀) (h : 0 ≤ D₀) : μ ≤ box L :=
  u.away.trans (Measure.restrict_mono (Ioc_subset_Ioc h (sub_le_self _ h)) le_rfl)

lemma Room.padded (u : Room μ D₀) (a : |x| ≤ D₀) (b : |y| ≤ D₀) (l : 2*D₀ < L) :
    μ + padding x y ≤ box L := by
  have i := (pad_bounds a).1
  have j := (pad_bounds b).2
  have p : Disjoint (Ioc (0:ℝ) (max x 0)) (Ioc (L-max (-y) 0) L) :=
    disjoint_left.mpr fun _ f g => by linarith [f.2,g.1,i.2,j.2]
  have q : Disjoint (Ioc D₀ (L-D₀)) (Ioc (0:ℝ) (max x 0) ∪ Ioc (L-max (-y) 0) L) := by
    apply disjoint_left.mpr
    rintro t ht (e|e) <;> linarith [ht.1,ht.2,e.1,e.2,i.2,j.2]
  apply (add_le_add_left u.away _).trans
  rw [padding,twoEnds,box,rightStrip,← Measure.restrict_union p measurableSet_Ioc,
    ← Measure.restrict_union q (measurableSet_Ioc.union measurableSet_Ioc)]
  have d := (abs_nonneg _).trans a
  exact Measure.restrict_mono (union_subset (Ioc_subset_Ioc d (sub_le_self _ d))
    (union_subset (Ioc_subset_Ioc le_rfl (by linarith [i.2]))
      (Ioc_subset_Ioc (by linarith [j.2]) le_rfl))) le_rfl

private def mismatch (μ ν : Measure ℝ) := (∫ t, b t ∂μ) - ∫ t, a t ∂ν

private lemma mismatch_le (u : Room μ D₀) (v : Room ν D₀) (h : 0 ≤ D₀) :
    |mismatch μ ν| ≤ D₀/2 := by
  have m {σ : Measure ℝ} (q : Room σ D₀) {f : ℝ → ℝ} (c : Continuous f)
      (e : ∀ {t}, t ∈ sector → 0 ≤ f t ∧ f t ≤ 1) :
      (∫ t, f t ∂σ) ∈ Icc 0 (D₀/2) := by
    have r := q.cap h
    have s := integral_mono_ae (integrable_sector r c)
      (integrable_sector r (continuous_const (y:=(1:ℝ)))) ((ae_sector r).mono fun _ ht => (e ht).2)
    rw [integral_const,smul_eq_mul,mul_one,← mass] at s
    exact ⟨integral_nonneg_of_ae ((ae_sector r).mono fun _ ht => (e ht).1),s.trans q.size⟩
  have i := m u continuous_b b_bounds
  have j := m v continuous_a a_bounds
  unfold mismatch
  exact abs_le.mpr ⟨by linarith [i.1,j.2],by linarith [i.2,j.1]⟩

private lemma adjusted_join (h : D₀ ∈ sector) (l : 2*D₀ < L) (u : Room μ D₀) (v : Room ν D₀)
    (i : |x| ≤ D₀) (j : |y| ≤ D₀) (k : |z| ≤ D₀)
    (e : adjust D₀ (mismatch μ ν) x y z = y) :
    Join (μ + padding x y) (ν + padding y z) := by
  obtain ⟨a₁,a₂,_,a₃,_⟩ := pad_small i j l
  obtain ⟨b₁,b₂,_,b₃,_⟩ := pad_small j k l
  have w : max y 0 - max (-y) 0 = y := by
    rcases le_total 0 y with p|p
    · rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),sub_zero]
    rw [max_eq_right p,max_eq_left (neg_nonneg.mpr p),zero_sub,neg_neg]
  simp only [adjust,clipped,mismatch,nearLoss,min_eq_left (pad_bounds i).1.2,
    min_eq_left (pad_bounds j).1.2,min_eq_left (pad_bounds j).2.2,min_eq_left (pad_bounds k).2.2] at e
  rw [Join,integral_add_measure (integrable_sector (u.cap h.1) continuous_b)
      (integrable_sector a₃ continuous_b),
    integral_add_measure (integrable_sector (v.cap h.1) continuous_a) (integrable_sector b₃ continuous_a),
    padding,padding,(twoEnds_integrals a₁ a₂).2.1,(twoEnds_integrals b₁ b₂).1]
  linarith only [w,e]

theorem close_three (h : D₀ ∈ sector) (l : 2*D₀ < L) (s : D₀ ≤ 1/16)
    (u : Room μ D₀) (v : Room ν D₀) (w : Room ξ D₀) :
    ∃ (K : Body) (x y z : ℝ), |x| ≤ D₀ ∧ |y| ≤ D₀ ∧ |z| ≤ D₀ ∧
      Realizes K (μ + padding x y) (ν + padding y z) (ξ + padding z x) ∧
      μ₀ K = μ + padding x y ∧ μ₁ K = ν + padding y z ∧ μ₂ K = ξ + padding z x := by
  obtain ⟨x,y,z,i,j,k,a,b,c⟩ := shifts_fixed h s (mismatch_le w u h.1)
    (mismatch_le u v h.1) (mismatch_le v w h.1)
  have p := u.padded i j l
  have q := v.padded j k l
  have r := w.padded k i l
  obtain ⟨K,R⟩ := green_realization p q r ⟨adjusted_join h l u v i j k b,
    adjusted_join h l v w j k i c,adjusted_join h l w u k i j a⟩
  exact ⟨K,x,y,z,i,j,k,R,R.measures p q r⟩

end Reuleaux
