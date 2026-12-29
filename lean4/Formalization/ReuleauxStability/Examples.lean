import Formalization.ReuleauxStability.TestingRadius
import Formalization.ReuleauxStability.Heptagon
import Formalization.ReuleauxStability.InvisibleGain

/-! §6. The split pentagons concentrate at the prescribed switch and
give both sharp expansions even for the infima over pentagons alone.
The heptagons have exactly the same limiting densities and moments
at both scales but a strictly smaller second coefficient. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

lemma mean_tail_bound {K : Body} (h : UnitWidth K) (m : 0 < sectorMass K)
    {z t : ℝ} (a : z ∈ Icc 0 π) (p : 0 ≤ t) :
    0 ≤ meanGap K z ∧ meanGap K z ≤ t + 4*tailEvent K z t := by
  have := angular_probability h m
  have i := angular_support h m
  let F := fun x => tailIndicator t (angularGap z x)
  have g : Integrable (angularGap z) (angularLaw K) := by
    apply Integrable.of_bound (continuous_angularGap z).aestronglyMeasurable π
    filter_upwards [i] with x hx
    have b := angularGap_bounds a hx
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  have f : Integrable F (angularLaw K) := by
    have u : Measurable (tailIndicator t) := measurable_const.indicator measurableSet_Ioi
    apply Integrable.of_bound (u.comp (continuous_angularGap z).measurable).aestronglyMeasurable 1
    filter_upwards with x
    by_cases e : t < angularGap z x <;> simp [tailIndicator,e]
  have l : (∫ x, angularGap z x ∂angularLaw K) ≤ ∫ x, t + 4*F x ∂angularLaw K := by
    apply integral_mono_ae g ((integrable_const t).add (f.const_mul 4))
    filter_upwards [i] with x hx
    change angularGap z x ≤ t + 4*F x
    rcases lt_or_ge t (angularGap z x) with e|e
    · simp only [F,tailIndicator,indicator_of_mem (show angularGap z x ∈ Ioi t from e),Pi.one_apply]
      linarith only [p,(angularGap_bounds a hx).2,pi_lt_four]
    simpa [F,tailIndicator,e.not_gt] using e
  rw [integral_add (integrable_const _) (f.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at l
  rw [← tail_integral]
  exact ⟨integral_nonneg_of_ae (i.mono fun _ hx => (angularGap_bounds a hx).1),l⟩

theorem split_concentration :
    Tendsto (fun s => meanGap (splitBody s) 0) (𝓝[>] 0) (𝓝 0) := by
  have a := split_endpoint_tail.mul right_zero
  rw [mul_zero] at a
  have b := (split_small.d_zero.const_mul 2).sqrt.add (a.const_mul 4)
  rw [mul_zero,sqrt_zero,mul_zero,add_zero] at b
  have v := split_small.pos.mono fun s p => mean_tail_bound (split_width s) p
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) (sqrt_nonneg (2*d (splitBody s)))
  apply tendsto_const_nhds.squeeze' b (v.mono fun _ h => h.1)
  filter_upwards [v,split_range] with s h p
  rw [div_mul_cancel₀ _ p.1.ne']
  exact h.2

theorem parameter_asymptotic :
    Tendsto (fun t => splitParameter t/√(2*t)) (𝓝[>] 0) (𝓝 1) := by
  have q := ((scale_limit split_distance_limit).comp parameter_limit).inv₀ one_ne_zero
  rw [inv_one] at q
  apply q.congr'
  filter_upwards [parameter_spec] with t h
  rw [Function.comp_apply,inv_div,distanceScale,← competitor,h.2]

/-- The two infima restricted to pentagons. Sharpness does not require
that a particular pentagon minimize the area at a fixed distance. -/
def pentagonArea (t : ℝ) := sInf (excess '' {K | ReuleauxPentagon K ∧ d K = t})
def pentagonRatio (t : ℝ) :=
  sInf {r : ℝ | ∃ K, ReuleauxPentagon K ∧ 0 < d K ∧ d K ≤ t ∧ excess K/d K = r}

lemma pentagon_bounds : ∀ᶠ t in 𝓝[>] (0:ℝ),
    pentagonArea t ∈ Icc (minArea t) (excess (competitor t)) ∧
    pentagonRatio t ∈ Icc (minRatio t) (excess (competitor t)/d (competitor t)) := by
  filter_upwards [sharp_pentagons.1,self_mem_nhdsWithin] with t h ht
  have p : 0 < d (competitor t) := h.2.symm ▸ (show 0 < t from ht)
  have a : excess (competitor t) ∈ excess '' {K | ReuleauxPentagon K ∧ d K = t} :=
    ⟨_,⟨h.1,h.2⟩,rfl⟩
  have b : excess (competitor t)/d (competitor t) ∈
      {r : ℝ | ∃ K, ReuleauxPentagon K ∧ 0 < d K ∧ d K ≤ t ∧ excess K/d K = r} :=
    ⟨_,h.1,p,h.2.le,rfl⟩
  obtain ⟨_,_,e,v⟩ := level_minimum (t:=t) ⟨_,h.1.1,h.2⟩
  have l : minArea t ∈ lowerBounds (excess '' {K | ReuleauxPentagon K ∧ d K = t}) := by
    rintro _ ⟨K,⟨u,i⟩,rfl⟩
    exact e.symm.trans_le (v K ⟨u.1,i⟩)
  have r : minRatio t ∈ lowerBounds
      {r : ℝ | ∃ K, ReuleauxPentagon K ∧ 0 < d K ∧ d K ≤ t ∧ excess K/d K = r} := by
    rintro _ ⟨K,u,i,j,rfl⟩
    exact csInf_le (ratio_bdd t) ⟨K,u.1,i,j,rfl⟩
  exact ⟨⟨le_csInf ⟨_,a⟩ l,csInf_le ⟨_,l⟩ a⟩,⟨le_csInf ⟨_,b⟩ r,csInf_le ⟨_,r⟩ b⟩⟩

theorem pentagon_infima :
    Tendsto (fun t => (leading*t-pentagonArea t)/√t^3) (𝓝[>] 0) (𝓝 beta) ∧
    Tendsto (fun t => (leading-pentagonRatio t)/√t) (𝓝[>] 0) (𝓝 beta) := by
  constructor
  · apply sharp_pentagons.2.squeeze' area_expansion
    · exact pentagon_bounds.mono fun _ v =>
        div_le_div_of_nonneg_right (sub_le_sub_left v.1.2 _) (by positivity)
    exact pentagon_bounds.mono fun _ v =>
      div_le_div_of_nonneg_right (sub_le_sub_left v.1.1 _) (by positivity)
  apply pentagon_ratio.squeeze' ratio_expansion
  · exact pentagon_bounds.mono fun _ v =>
      div_le_div_of_nonneg_right (sub_le_sub_left v.2.2 _) (sqrt_nonneg _)
  exact pentagon_bounds.mono fun _ v =>
    div_le_div_of_nonneg_right (sub_le_sub_left v.2.1 _) (sqrt_nonneg _)

theorem split_scale_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      |s-distanceScale (splitBody s)-(1+kappa)*s^2/2| ≤ C*s^3 := by
  obtain ⟨C,p,b⟩ := split_distance_expansion
  have m : (1+kappa)/2 ∈ Ioo 0 2 := ⟨by linarith [kappa_pos],by linarith [kappa_le]⟩
  refine ⟨2*C+2,by positivity,?_⟩
  filter_upwards [split_range,split_scale_gap.eventually (isOpen_Ioo.mem_nhds m)] with s h g
  let t := distanceScale (splitBody s)
  have l : t^2 = 2*d (splitBody s) := sq_sqrt (mul_nonneg (by norm_num) (d_nonneg _))
  have q := pow_pos h.1 2
  have i := (lt_div_iff₀ q).mp g.1
  have j := (div_lt_iff₀ q).mp g.2
  have y : 0 ≤ s-t := by change 0*s^2 < s-t at i; linarith
  have o : s-t ≤ 2*s^2 := j.le
  have u := mul_nonneg (mul_nonneg (by linarith [kappa_pos] : 0 ≤ 1+kappa) q.le) y
  have v := mul_le_mul (mul_le_mul_of_nonneg_right
    (by linarith [kappa_le] : 1+kappa ≤ 2) q.le) o y (by positivity)
  obtain ⟨a₁,a₂⟩ := abs_le.mp (b s h.2.1 h.2.2)
  have d₀ : 0 ≤ t := sqrt_nonneg _
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg h.1 d₀)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right d₀) (by have := h.1; positivity))
  rw [← abs_of_pos (add_pos_of_pos_of_nonneg h.1 d₀),← abs_mul]
  change |(s-t-(1+kappa)*s^2/2)*(s+t)| ≤ _
  exact abs_le.mpr ⟨by linarith only [a₂,l,u,show 0 ≤ s^4 by positivity],
    by linarith only [a₁,l,v]⟩

def BothScales (K : ℝ → Body) :=
  Selected (𝓝[>] 0) K (fun s => layerScale (K s)) ∧
  Selected (𝓝[>] 0) K (fun s => distanceScale (K s))

theorem invisible_layer {c : ℝ} (p : 0 < c) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), ReuleauxPentagon (splitBody s) ∧ ReuleauxHeptagon (invisibleBody c s)) ∧
    Small (𝓝[>] 0) splitBody ∧ Small (𝓝[>] 0) (invisibleBody c) ∧
    BothScales splitBody ∧ BothScales (invisibleBody c) ∧
    Tendsto (fun s => gain (splitBody s)) (𝓝[>] 0) (𝓝 beta) ∧
    Tendsto (fun s => gain (invisibleBody c s)) (𝓝[>] 0) (𝓝 (beta-(√2)^3*(c*w (L/2)))) ∧
    beta-(√2)^3*(c*w (L/2)) < beta := by
  have a := invisible_family p
  refine ⟨?_,split_small,a.small,split_selected,a.selected,split_gain,invisible_gain p,
    sub_lt_self _ (mul_pos (by positivity) (invisibleCost_pos p))⟩
  filter_upwards [Ioo_mem_nhdsGT L_pos,invisible_heptagon p] with s h y using ⟨split_pentagon h,y⟩

/- A change of switch cannot repair a failed tail estimate: two balls
of radius less than L/2 about distinct switches are disjoint. -/
lemma switch_minimum {K : Body} (h : UnitWidth K) (p : 0 < sectorMass K)
    {t z : ℝ} (r : t < L/2) (a : tailEvent K 0 t ≤ 1/2) (b : SwitchAngle z) :
    tailEvent K 0 t ≤ tailEvent K z t := by
  rcases b with rfl|b
  · exact le_rfl
  have := angular_probability h p
  have i : (angularLaw K).real (Icc 0 π) = 1 := by
    rw [measureReal_def,(ae_mem_iff_measure_eq measurableSet_Icc.nullMeasurableSet).mp
      (angular_support h p),measure_univ,ENNReal.toReal_one]
  have e : Icc (0:ℝ) π ⊆ {x | t < angularGap 0 x} ∪ {x | t < angularGap z x} := by
    intro x hx
    by_cases q : t < angularGap 0 x
    · exact Or.inl q
    right
    have l : L ≤ z ∧ z ≤ 2*L := by rcases b with rfl|rfl <;> constructor <;> linarith [L_pos]
    rw [angularGap,zero_sub,abs_neg,abs_of_nonneg hx.1,short,not_lt,min_le_iff] at q
    change t < min |z-x| (π-|z-x|)
    have d : π=3*L := by unfold L; ring
    apply lt_min
    · rcases q with q|q
      · linarith [l.1,le_abs_self (z-x)]
      linarith [l.2,neg_le_abs (z-x)]
    rw [lt_sub_comm,abs_lt]
    constructor <;> linarith [l.1,l.2,hx.1,hx.2,L_pos]
  have y := (measureReal_mono (μ:=angularLaw K) e).trans (measureReal_union_le _ _)
  rw [i] at y
  unfold tailEvent at *
  linarith

lemma tail_obstruction {K : ℝ → Body} {m R : ℝ} (h : Small (𝓝[>] 0) K)
    (d₀ : Tendsto (fun s => d (K s)/s^2) (𝓝[>] 0) (𝓝 (1/2))) (p : 0 < m)
    (e : Tendsto (fun s => tailEvent (K s) 0 (R*√(2*d (K s)))/s) (𝓝[>] 0) (𝓝 m))
    (z : ℝ → ℝ) (a : ∀ s, SwitchAngle (z s)) :
    ¬ Tendsto (fun s => tailEvent (K s) (z s) (R*√(2*d (K s)))/√(d (K s))) (𝓝[>] 0) (𝓝 0) := by
  intro b
  have t := (h.d_zero.const_mul 2).sqrt.const_mul R
  rw [mul_zero,sqrt_zero,mul_zero] at t
  have v := e.mul right_zero
  rw [mul_zero] at v
  have q := b.mul d₀.sqrt
  rw [zero_mul] at q
  apply p.not_ge
  apply le_of_tendsto_of_tendsto e q
  filter_upwards [h.good,h.pos,split_range,t.eventually (Iio_mem_nhds (half_pos L_pos)),
    v.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with s w u i r j
  rw [div_mul_cancel₀ _ i.1.ne'] at j
  rw [sqrt_div (d_nonneg _),sqrt_sq i.1.le,← mul_div_assoc,
    div_mul_cancel₀ _ (sqrt_pos.mpr w.2.2).ne']
  exact div_le_div_of_nonneg_right (switch_minimum w.1 u r (le_of_lt j) (a s)) i.1.le

theorem endpoint_excluded (z : ℝ → ℝ) (a : ∀ s, SwitchAngle (z s)) :
    ¬ Tendsto (fun s => tailEvent (splitBody s) (z s) (√(2*d (splitBody s)))/√(d (splitBody s)))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [one_mul] using tail_obstruction (R:=1) split_small split_distance_limit
    (add_pos zero_lt_one kappa_pos) (by simpa only [one_mul] using split_endpoint_tail) z a

theorem invisible_tail_failure {c R : ℝ} (p : 0 < c) (r : 1 < R)
    (z : ℝ → ℝ) (a : ∀ s, SwitchAngle (z s)) :
    ¬ Tendsto (fun s => tailEvent (invisibleBody c s) (z s) (R*√(2*d (invisibleBody c s))) /
        √(d (invisibleBody c s))) (𝓝[>] 0) (𝓝 0) :=
  tail_obstruction (invisible_family p).small (invisible_family p).distance
    (div_pos (invisibleCost_pos p) kappa_pos) (invisible_tail p r) z a

theorem side_tail_failure {r R : ℝ} (q : 1 < R) (l : R < r)
    (z : ℝ → ℝ) (a : ∀ s, SwitchAngle (z s)) :
    ¬ Tendsto (fun s => tailEvent (sideBody r s) (z s) (R*√(2*d (sideBody r s))) /
        √(d (sideBody r s))) (𝓝[>] 0) (𝓝 0) := by
  have p := q.trans l
  exact tail_obstruction (side_family p).small (side_family p).distance
    (mul_pos (by norm_num) (zero_lt_one.trans p)) (side_tail_inner p q l) z a

theorem single_radius_counterexample {R : ℝ} (h : 1 < R) :
    ∃ K : ℝ → Body, Small (𝓝[>] 0) K ∧ BothScales K ∧
      Tendsto (fun s => tailEvent (K s) 0 (R*√(2*d (K s)))/√(d (K s))) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun s => gain (K s)) (𝓝[>] 0) (𝓝 beta) := by
  obtain ⟨r,a,b⟩ := exists_between h
  exact ⟨sideBody r,(side_family a).small,(side_family a).selected,
    (single_radius_insufficient a).2.2.1 R b,side_not_sharp a⟩

end Reuleaux
