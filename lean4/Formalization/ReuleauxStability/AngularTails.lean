import Formalization.ReuleauxStability.AngularConcentration

/-! Corollary 5.3 in the same angular coordinates as Theorem 3.1.
All three tail identities use strict inequality outside the ball. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

def tailEvent (K : Body) (z t : ℝ) := (angularLaw K).real {x | t < angularGap z x}
def tailIndicator (t : ℝ) := (Ioi t).indicator (1 : ℝ → ℝ)
def SwitchAngle (z : ℝ) := z = 0 ∨ z = L ∨ z = 2*L

variable {μ ν ξ : Measure ℝ} {K T : Body} {t z : ℝ}

lemma tail_integral (K : Body) (z t : ℝ) :
    (∫ x, tailIndicator t (angularGap z x) ∂angularLaw K) = tailEvent K z t := by
  have m : MeasurableSet {x | t < angularGap z x} :=
    measurableSet_lt measurable_const (continuous_angularGap z).measurable
  rw [tailEvent,← integral_indicator_one m]
  apply integral_congr_ae
  filter_upwards with x
  simp [tailIndicator,indicator]

lemma tail_weight_integral (μ : Measure ℝ) (t : ℝ) :
    (∫ x, tailIndicator t x * wt x ∂μ) = S*W (outside μ t) := by
  rw [← E,E_integral,outside,compl_Iic,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : t < x <;> simp [tailIndicator,a]

lemma chart_tail (a : μ ≤ box L) (b : ν ≤ box L) (c : ξ ≤ box L) (l : t < L) :
    chartTest μ ν ξ 0 (tailIndicator t) =
      S*(W (outside μ t)+W (outside (rev ξ) t)+W ν) := by
  have i : (∫ x, tailIndicator t |0-x| * wt x ∂μ) = S*W (outside μ t) := by
    rw [← tail_weight_integral]
    apply integral_congr_ae
    filter_upwards [ae_sector a] with x hx
    rw [zero_sub,abs_neg,abs_of_nonneg hx.1]
  have j : (∫ x, tailIndicator t (short (L-0+x))*wt x ∂ν) = S*W ν := by
    rw [← E,E_integral]
    apply integral_congr_ae
    filter_upwards [ae_sector b] with x hx
    have e : t < short (L-0+x) := lt_min (by linarith [hx.1])
      (by linarith [hx.2,show π=3*L by unfold L; ring])
    rw [tailIndicator,indicator_of_mem (show short (L-0+x) ∈ Ioi t from e),Pi.one_apply,one_mul]
  have k : (∫ x, tailIndicator t (short (0+(L-x)))*wt x ∂ξ) =
      S*W (outside (rev ξ) t) := by
    have m : Measurable (fun x => tailIndicator t x * wt x) :=
      (measurable_const.indicator measurableSet_Ioi).mul continuous_wt.measurable
    rw [← tail_weight_integral,rev,integral_map (by fun_prop) m.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_sector c] with x hx
    rw [zero_add,short,min_eq_left (by linarith [L_half_pi,hx.1]),wt,wt,w_flip]
  rw [chartTest,i,j,k]
  ring

theorem switch_tails (h : UnitWidth K) (l : t < L) :
    tailEvent K 0 t = tailFraction K t ∧
    tailEvent K L t = tailFraction (arc₂ (arc₂ K)) t ∧
    tailEvent K (2*L) t = tailFraction (arc₂ K) t := by
  have a : μ₀ K ≤ box L := h.defect_cap
  have b : μ₁ K ≤ box L := (h.rotate _).defect_cap
  have c : μ₂ K ≤ box L := (h.rotate _).defect_cap
  have m : Measurable (tailIndicator t) := measurable_const.indicator measurableSet_Ioi
  have w := angular_charts h zero_mem m (by
    intro x _
    by_cases y : t < x <;> simp [tailIndicator,y])
  obtain ⟨i,j,k⟩ := cycle_measures K
  obtain ⟨u,v,r⟩ := cycle_measures (arc₂ K)
  simp only [tailFraction,tailWeight,incident,u,v,r,i,j,k,cycle_mass]
  simpa only [add_zero,tail_integral,chart_tail a b c l,chart_tail b c a l,chart_tail c a b l,
    mul_div_mul_left _ _ S_pos.ne'] using w

def SwitchTail (K T : Body) (z : ℝ) :=
  ∀ t : ℝ, t < L → tailEvent K z t = tailFraction T t

lemma Relabel.switch (r : Relabel K T) (h : UnitWidth K) :
    ∃ z, SwitchAngle z ∧ SwitchTail K T z := by
  rcases r with rfl|rfl|rfl
  · exact ⟨0,.inl rfl,fun _ l => (switch_tails h l).1⟩
  · exact ⟨2*L,.inr (.inr rfl),fun _ l => (switch_tails h l).2.2⟩
  exact ⟨L,.inr (.inl rfl),fun _ l => (switch_tails h l).2.1⟩

lemma SwitchAngle.relabel (r : SwitchAngle z) (h : UnitWidth K) :
    ∃ T, Relabel K T ∧ SwitchTail K T z := by
  rcases r with rfl|rfl|rfl
  · exact ⟨K,.inl rfl,fun _ l => (switch_tails h l).1⟩
  · exact ⟨arc₂ (arc₂ K),.inr (.inr rfl),fun _ l => (switch_tails h l).2.1⟩
  exact ⟨arc₂ K,.inr (.inl rfl),fun _ l => (switch_tails h l).2.2⟩

variable {A U : ℕ → Body} {z₀ : ℕ → ℝ}

lemma switch_limit (h : ∀ i, UnitWidth (A i)) (n : ∀ᶠ i in atTop, Nodes (A i))
    (d₀ : Tendsto (fun i => d (A i)) atTop (𝓝 0)) (r : ∀ i, Relabel (A i) (U i))
    (v : ∀ i, SwitchTail (A i) (U i) (z₀ i)) (R : ℝ) :
    (fun i => tailFraction (U i) (R*√(2*d (U i)))/√(d (U i))) =ᶠ[atTop]
      fun i => tailEvent (A i) (z₀ i) (R*√(2*d (A i)))/√(d (A i)) := by
  have e := (d₀.const_mul 2).sqrt.const_mul R
  rw [mul_zero,sqrt_zero,mul_zero] at e
  filter_upwards [n,e.eventually (Iio_mem_nhds L_pos)] with i a b
  rw [((r i).data (h i) a).2.2.2.1,v i _ b]

theorem angular_corollary_5_3 (K : ℕ → Body) (h : ∀ i, UnitWidth (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    ∃ m : ℕ → Motion, let A := fun i => moved (K i) (m i);
      (∀ᶠ i in atTop, Nodes (A i) ∧ dist (A i) triangle ≤ 245*d (K i) ∧
        IsProbabilityMeasure (angularLaw (A i))) ∧
      (Tendsto (fun i => gain (K i)) atTop (𝓝 beta) ↔
        ∃ z : ℕ → ℝ, (∀ i, SwitchAngle (z i)) ∧ ∀ R : ℝ, 1 < R →
          Tendsto (fun i => (angularLaw (A i)).real {x | R*√(2*d (K i)) < angularGap (z i) x} /
            √(d (K i))) atTop (𝓝 0)) := by
  obtain ⟨m,a,b⟩ := corollary_5_3 K h p t
  let A := fun i => moved (K i) (m i)
  have w : ∀ i, UnitWidth (A i) := fun i => (h i).move _
  have n : ∀ᶠ i in atTop, Nodes (A i) := a.mono fun _ e => e.1
  have e : ∀ i, d (A i) = d (K i) := fun i => orbit_invariant ..
  have u : Tendsto (fun i => d (A i)) atTop (𝓝 0) := t.congr' (Eventually.of_forall fun i => (e i).symm)
  refine ⟨m,a.mono fun i v => ⟨v.1,v.2,(matched_probability (w i) v.1
    ((p i).trans_eq (e i).symm)).1⟩,b.trans ?_⟩
  constructor
  · rintro ⟨T,r,y⟩
    choose z q f using fun i => (r i).switch (w i)
    refine ⟨z,q,fun R hR => (y R hR).congr' ?_⟩
    simpa only [e,tailEvent] using switch_limit w n u r f R
  rintro ⟨z,q,y⟩
  choose T r f using fun i => (q i).relabel (w i)
  refine ⟨T,r,fun R hR => (y R hR).congr' ?_⟩
  simpa only [e,tailEvent] using (switch_limit w n u r f R).symm

end Reuleaux
