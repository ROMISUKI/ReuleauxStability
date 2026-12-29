import Formalization.ReuleauxStability.CubicBound
import Formalization.ReuleauxStability.Leading
import Formalization.ReuleauxStability.Pentagon

/-! Theorem 1.1 and the inverse expansion. Each little-o assertion is
expressed by a one-sided limit of the normalized difference. -/
noncomputable section
namespace Reuleaux
open Real Set Filter
open scoped Topology

theorem second_limsup (K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
    (p : ∀ i, 0 < d (K i)) (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    limsup (fun i => (gain (K i) : EReal)) atTop ≤ beta := by
  have u : Tendsto (fun i => d (K i)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall p⟩
  by_contra! e
  obtain ⟨b,q,r⟩ := EReal.lt_iff_exists_real_btwn.mp e
  apply r.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [u.eventually (universal_gain b (EReal.coe_lt_coe_iff.mp q))] with i hi
  exact EReal.coe_le_coe_iff.mpr ((div_lt_iff₀ (pow_pos (sqrt_pos.mpr (p i)) 3)).mpr
    (hi _ (h i) rfl)).le

theorem area_expansion :
    Tendsto (fun t => (leading*t-minArea t)/√t^3) (𝓝[>] 0) (𝓝 beta) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [sharp_side b hb,self_mem_nhdsWithin] with t e ht
    rw [lt_div_iff₀ (pow_pos (sqrt_pos.mpr (show 0 < t from ht)) 3)]
    linarith [e.1,e.2]
  · intro b hb
    obtain ⟨δ,p,l⟩ := small_levels
    filter_upwards [universal_gain b hb,Ioo_mem_nhdsGT p] with t e ht
    obtain ⟨K,w,d,r,_⟩ := l _ (Ioo_subset_Icc_self ht)
    rw [div_lt_iff₀ (pow_pos (sqrt_pos.mpr ht.1) 3),← r]
    exact e K w d

theorem ratio_expansion :
    Tendsto (fun t => (leading-minRatio t)/√t) (𝓝[>] 0) (𝓝 beta) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [sharp_ratio_side b hb,self_mem_nhdsWithin] with t e ht
    rw [lt_div_iff₀ (sqrt_pos.mpr (show 0 < t from ht))]
    linarith [e.1,e.2]
  · intro b hb
    obtain ⟨a,ha,u⟩ := exists_between hb
    obtain ⟨δ,p,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (universal_gain a ha)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from p),area_ratio_order] with t ht m
    have q : leading-a*√t ≤ minRatio t := by
      apply le_csInf m.1
      rintro _ ⟨K,w,x,y,rfl⟩
      have e := l (show d K ∈ Ioo 0 δ from ⟨x,y.trans_lt ht.2⟩)
      have i := e K w rfl
      rw [pow_succ _ 2,sq_sqrt x.le] at i
      rw [le_div_iff₀ x]
      linarith only [i,mul_le_mul_of_nonneg_left (sqrt_le_sqrt y)
        (mul_nonneg (beta_pos.trans ha).le x.le)]
    exact lt_of_le_of_lt ((div_le_iff₀ (sqrt_pos.mpr ht.1)).mpr (by linarith)) u

theorem theorem_1_1 :
    (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∃ K : Body, UnitWidth K ∧ d K = t ∧
      excess K = minArea t ∧ ∀ T : Body, UnitWidth T → d T = t → excess K ≤ excess T) ∧
    Tendsto (fun t => (leading*t-minArea t)/√t^3) (𝓝[>] 0) (𝓝 beta) ∧
    Tendsto (fun t => (leading-minRatio t)/√t) (𝓝[>] 0) (𝓝 beta) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ReuleauxPentagon (competitor t) ∧ d (competitor t) = t) ∧
    Tendsto (fun t => (leading*t-excess (competitor t))/√t^3) (𝓝[>] 0) (𝓝 beta) :=
  ⟨small_levels,area_expansion,ratio_expansion,sharp_pentagons⟩

def inverseCoeff := beta*√(1/leading)^3/leading

lemma inverse_scale {f : ℝ → ℝ} (p : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < f z)
    (t : Tendsto f (𝓝[>] 0) (𝓝 0))
    (l : Tendsto (fun z => f z/z) (𝓝[>] 0) (𝓝 (1/leading))) :
    Tendsto (fun z => (f z-minArea (f z)/leading)/√z^3) (𝓝[>] 0) (𝓝 inverseCoeff) := by
  have e : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨t,p⟩
  apply (((area_expansion.comp e).mul (l.sqrt.pow 3)).div_const leading).congr'
  filter_upwards [p,self_mem_nhdsWithin] with z h hz
  dsimp only [Function.comp_apply]
  rw [sqrt_div h.le,div_pow]
  have q := leading_pos
  have b : 0 < z := hz
  field_simp

theorem inverse_expansion :
    Tendsto (fun z => (maxDist z - z/leading)/√z^3) (𝓝[>] 0) (𝓝 inverseCoeff) := by
  have p : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < maxDist z := by
    filter_upwards [inverse_lower,self_mem_nhdsWithin] with z h hz
    exact (div_pos (show 0<z from hz) leading_pos).trans_le h
  let f := fun z => maxDist z+z^2
  have q : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < f z := p.mono fun z h => add_pos_of_pos_of_nonneg h (sq_nonneg _)
  have t : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using inverse_tends_zero.add (right_zero.pow 2)
  have l : Tendsto (fun z => f z/z) (𝓝[>] 0) (𝓝 (1/leading)) := by
    have e := leading_inverse.add right_zero
    rw [add_zero] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : 0 < z := hz
    unfold f
    field_simp
  have a := (inverse_scale q t l).sub right_zero.sqrt
  rw [sqrt_zero,sub_zero] at a
  apply a.squeeze' (inverse_scale p inverse_tends_zero leading_inverse)
  · obtain ⟨δ,hδ,i⟩ := small_levels
    filter_upwards [q,t.eventually (Iio_mem_nhds hδ),self_mem_nhdsWithin] with z h b hz
    have w : 0 < z := hz
    obtain ⟨K,k,d,r,_⟩ := i (f z) ⟨h.le,le_of_lt b⟩
    have u : z ≤ minArea (f z) := by
      by_contra! e
      obtain ⟨T,_,v,m⟩ := budget_maximum w.le
      have g := (m K ⟨k,r.trans_le e.le⟩).trans_eq v
      rw [d] at g
      unfold f at g
      linarith [pow_pos w 2]
    have s : √z*√z^3 = z^2 := by
      rw [← pow_succ',show 3+1=2*2 by decide,pow_mul,sq_sqrt w.le]
    have j := pow_pos (sqrt_pos.mpr w) 3
    rw [div_sub' j.ne',div_le_div_iff_of_pos_right j,mul_comm _ (√z),s]
    unfold f at *
    linarith only [div_le_div_of_nonneg_right u leading_pos.le]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have w : 0 < z := hz
    obtain ⟨K,⟨k,b⟩,d,_⟩ := budget_maximum w.le
    obtain ⟨_,_,e,m⟩ := level_minimum (t:=maxDist z) ⟨K,k,d⟩
    have q := e.symm.trans_le ((m K ⟨k,d⟩).trans b)
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right q leading_pos.le) _) (by positivity)

end Reuleaux
