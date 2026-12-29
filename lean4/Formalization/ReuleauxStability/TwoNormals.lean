import Formalization.ReuleauxStability.TwoLengths

/-! §3, lines 361–364. A positive lower bound for the shorter
length fraction gives a strict, uniform first-order loss. This
does not require convergence of the ratio of the two lengths. -/
noncomputable section
namespace Reuleaux
open Real Set Filter
open scoped Topology

variable {ι : Type*} {F : Filter ι} {K : ι → Body} {s t : ι → ℝ}
  {P Q : InteriorNormal} {η C : ℝ}

lemma dispersion_loss {A : Body} (w : UnitWidth A) (n : Nodes A)
    (p : 0 < sectorMass A) (m : η ≤ dispersion A) :
    η*(S*sectorMass A) ≤ 44*(S*sectorMass A-linearDist A) := by
  obtain ⟨a,b,c,_⟩ := green_representation w n
  have e : 0 < total (μ₀ A) (μ₁ A) (μ₂ A) := by rw [total_eq]; exact mul_pos S_pos p
  have q := (le_div_iff₀ e).mp (show η ≤ spread (μ₀ A) (μ₁ A) (μ₂ A) from m)
  have r := q.trans (concentration_necessary a b c e)
  rwa [fitGap,total_eq,← sectorMass,← actual_D w n] at r

lemma Small.strict_loss (u : Small F K) (p : 0 < η)
    (v : ∀ᶠ i in F, η ≤ dispersion (K i)) :
    ∀ᶠ i in F, leading + leading*η/176 < excess (K i)/d (K i) := by
  obtain ⟨area,err⟩ := u.first
  have h := leading_pos
  have q : leading-leading*η/176 < leading := by linarith [mul_pos h p]
  filter_upwards [u.good,u.pos,v,area.eventually (Ioi_mem_nhds q),
    err.eventually (Iio_mem_nhds (show 0 < η/88 by positivity))] with i a b c m e
  have r := mul_pos S_pos b
  have f := (lt_div_iff₀ r).mp (show leading-leading*η/176 < excess (K i)/(S*sectorMass (K i)) from m)
  have g := (div_lt_iff₀ r).mp
    (show (d (K i)-linearDist (K i))/(S*sectorMass (K i)) < η/88 from e)
  have y : d (K i) < (1-η/88)*(S*sectorMass (K i)) := by
    linarith only [g,dispersion_loss a.1 a.2.1 b c]
  rw [lt_div_iff₀ a.2.2]
  apply (mul_lt_mul_of_pos_left y (by positivity : 0 < leading + leading*η/176)).trans_le
  apply le_trans _ f.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg h.le (sq_nonneg η)]) r.le

private lemma shorter_fraction {s t : ℝ} (a : 0 < s) (b : 0 < t) (c : 0 < C)
    (l : s ≤ C*t ∧ t ≤ C*s) : 1/(C+1) ≤ min s t/(s+t) := by
  rw [div_le_div_iff₀ (by positivity) (add_pos a b)]
  rcases min_choice s t with h|h <;> rw [h] <;> linarith [l.1,l.2]

/-- The gap depends only on the two fixed sites and the comparison
constant, even for oscillating lengths. -/
theorem comparable_insertion_loss (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i)) (c : 0 < C)
    (l : ∀ᶠ i in F, s i ≤ C*t i ∧ t i ≤ C*s i) :
    ∀ᶠ i in F, leading + leading*(separationWeight P Q * (1/(C+1))/100)/176 <
      excess (K i)/d (K i) := by
  have v := separationWeight_pos m
  apply (two_insertions_small a b h).strict_loss (η:=separationWeight P Q * (1/(C+1))/100)
    (by positivity)
  have p : 0 < separationWeight P Q * (1/(C+1))/388 := by positivity
  filter_upwards [bands_ready P Q a b,h,l,(lengths_zero a b).eventually (Iio_mem_nhds p)]
    with i r e y z
  have q := shorter_fraction r.1.inside.pos r.2.1.inside.pos c y
  have g := (mul_le_mul_of_nonneg_left q v.le).trans (e.fraction_bounds r.1 r.2.1 r.2.2).1
  change s i + t i < _ at z
  linarith only [g,z]

theorem comparable_insertion_liminf [F.NeBot] (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i)) (c : 0 < C)
    (l : ∀ᶠ i in F, s i ≤ C*t i ∧ t i ≤ C*s i) :
    leading < liminf (fun i => excess (K i)/d (K i)) F := by
  have u := two_insertions_small a b h
  have ub : IsBoundedUnder (· ≤ ·) F (fun i => excess (K i)/d (K i)) :=
    ⟨2*π,eventually_map.mpr (u.good.mono fun _ e => (div_le_iff₀ e.2.2).mpr (excess_upper e.1))⟩
  have r := comparable_insertion_loss m a b h c l
  have p := separationWeight_pos m
  have q := leading_pos
  apply lt_of_lt_of_le _ (le_liminf_of_le ub.isCoboundedUnder_ge (r.mono fun _ e => e.le))
  exact lt_add_of_pos_right _ (by positivity)

/-- A uniform first-order loss also forces two-sided comparability:
if zero were a cluster point of the shorter fraction, the sharp ratio
would recur along a finer filter. -/
theorem strict_loss_iff_comparable [F.NeBot] (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i)) :
    leading < liminf (fun i => excess (K i)/d (K i)) F ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, s i ≤ C*t i ∧ t i ≤ C*s i := by
  refine ⟨fun v => ?_,fun ⟨_,c,l⟩ => comparable_insertion_liminf m a b h c l⟩
  obtain ⟨z,p,q⟩ := exists_between v
  have u := two_insertions_small a b h
  have lb : IsBoundedUnder (· ≥ ·) F (fun i => excess (K i)/d (K i)) :=
    ⟨0,eventually_map.mpr (u.good.mono fun _ w =>
      div_nonneg (blaschke_lebesgue w.1).1 w.2.2.le)⟩
  have n : ¬ MapClusterPt 0 F (fun i => min (s i) (t i)/(s i+t i)) := by
    intro e
    obtain ⟨U,f,r⟩ := mapClusterPt_iff_ultrafilter.mp e
    have g := (two_insertions_iff m (a.mono_left f) (b.mono_left f) (h.filter_mono f)).mpr r
    have d₀ := (eventually_lt_of_lt_liminf q lb).filter_mono f
    obtain ⟨i,l,k⟩ := (d₀.and (g.eventually (Iio_mem_nhds p))).exists
    exact l.not_ge (le_of_lt k)
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at n
  simp only [not_forall,exists_prop,not_frequently] at n
  obtain ⟨ε,r,e⟩ := n
  refine ⟨1/ε,by positivity,?_⟩
  filter_upwards [e,bands_ready P Q a b] with i w k
  have c := k.1.inside.pos
  have d₀ := k.2.1.inside.pos
  have j := add_pos c d₀
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (le_min c.le d₀.le) j.le),not_lt,le_div_iff₀ j,le_min_iff] at w
  rw [one_div,inv_mul_eq_div,inv_mul_eq_div,le_div_iff₀ r,le_div_iff₀ r]
  exact ⟨by linarith only [w.2,mul_pos r d₀],by linarith only [w.1,mul_pos r c]⟩

/-- For any two fixed, distinct non-switch directions modulo π and
any two positive lengths tending to zero, construct the bodies and
give both first-order conclusions for the very same family. -/
theorem two_normal_heptagons [F.NeBot] (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0)) :
    ∃ K : ι → Body,
      (∀ᶠ i in F, ReuleauxHeptagon (K i) ∧ TwoInserted (K i) P Q (s i) (t i) ∧
        Matched (μ₀ (K i)) (μ₁ (K i)) (μ₂ (K i)) ∧ 0 < d (K i)) ∧
      Tendsto (fun i => dist (K i) triangle) F (𝓝 0) ∧ Tendsto (fun i => d (K i)) F (𝓝 0) ∧
      (Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 leading) ↔
        Tendsto (fun i => min (s i) (t i)/(s i+t i)) F (𝓝 0)) ∧
      (leading < liminf (fun i => excess (K i)/d (K i)) F ↔
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, s i ≤ C*t i ∧ t i ≤ C*s i) := by
  classical
  obtain ⟨ε,hε,f⟩ := insert_two m
  let R := fun i A => ReuleauxHeptagon A ∧ TwoInserted A P Q (s i) (t i)
  let K := fun i => if h : ∃ A, R i A then h.choose else triangle
  have r : ∀ᶠ i in F, R i (K i) := by
    filter_upwards [a.eventually self_mem_nhdsWithin,b.eventually self_mem_nhdsWithin,
      (lengths_zero a b).eventually (Iio_mem_nhds hε)] with i p q l
    have v : ∃ A, R i A := f _ _ p q l
    unfold K
    rw [dite_eq_left v]
    exact v.choose_spec
  have e := r.mono fun _ y => y.2
  have u := two_insertions_small a b e
  refine ⟨K,?_,?_,u.d_zero,two_insertions_iff m a b e,strict_loss_iff_comparable m a b e⟩
  · exact (r.and u.good).mono fun _ w => ⟨w.1.1,w.1.2,w.1.2.matching,w.2.2.2⟩
  have z := u.small.const_mul (1+S)
  rw [mul_zero] at z
  exact tendsto_const_nhds.squeeze' z (Eventually.of_forall fun _ => dist_nonneg)
    (u.good.mono fun _ w => matched_dist_bound w.1 w.2.1)

end Reuleaux
