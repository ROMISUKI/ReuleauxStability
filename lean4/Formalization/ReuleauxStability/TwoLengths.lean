import Formalization.ReuleauxStability.TwoDirections

/-! Comparison with the fraction of total length in the shorter
insertion. In particular no limiting length ratio is required. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

variable {P Q : InteriorNormal} {A : Body} {u v' : ℝ}

def separationWeight (P Q : InteriorNormal) :=
  angularGap P.angle Q.angle * weightFloor P Q

lemma separationWeight_pos (m : P.angle ≠ Q.angle) : 0 < separationWeight P Q :=
  mul_pos (angularGap_pos m) (weightFloor_pos P Q)

lemma dispersion_nn (h : UnitWidth A) : 0 ≤ dispersion A := by
  rw [dispersion,spread,total_eq,← sectorMass]
  exact div_nonneg (least_nn h.defect_cap (h.rotate _).defect_cap (h.rotate _).defect_cap)
    (mul_nonneg S_pos.le (sectorMass_nonneg h))

lemma TwoInserted.fraction_bounds (h : TwoInserted A P Q u v') (a : BandScale P u)
    (b : BandScale Q v') (l : 8*(u+v') < L) :
    separationWeight P Q * (min u v'/(u+v')) ≤ 50*dispersion A + 194*(u+v') ∧
    weightFloor P Q * dispersion A ≤ 8*(min u v'/(u+v')) + 194*(u+v') := by
  obtain ⟨i,j⟩ := a.floor b
  have p := (weightFloor_pos P Q).le
  have q := angularGap_bounds (Ioo_subset_Icc_self P.angle_mem) (Ioo_subset_Icc_self Q.angle_mem)
  have n := dispersion_nn h.1
  have d := add_pos a.inside.pos b.inside.pos
  have e := h.size a b l
  have y := abs_le.mp (two_direction_estimate h a b l)
  have k : weightFloor P Q * min u v' ≤ min (P.weight u) (Q.weight v') :=
    le_min ((mul_le_mul_of_nonneg_left (min_le_left ..) p).trans i)
      ((mul_le_mul_of_nonneg_left (min_le_right ..) p).trans j)
  have g : min (P.weight u) (Q.weight v') ≤ 2*min u v' := by
    rcases min_choice u v' with f|f
    · rw [f]; exact (min_le_left ..).trans a.upper
    rw [f]; exact (min_le_right ..).trans b.upper
  have w := mul_le_mul (q.2.trans pi_lt_four.le) g
    ((mul_nonneg p (le_min a.inside.pos.le b.inside.pos.le)).trans k) (by norm_num)
  constructor
  · apply le_of_mul_le_mul_right _ d
    rw [mul_assoc,div_mul_cancel₀ _ d.ne',separationWeight]
    linarith only [mul_le_mul_of_nonneg_left k q.1,mul_le_mul_of_nonneg_left e.2 n,y.1]
  apply le_of_mul_le_mul_right _ d
  rw [add_mul,mul_assoc (8:ℝ),div_mul_cancel₀ _ d.ne']
  linarith only [w,mul_le_mul_of_nonneg_left e.1 n,y.2]

variable {ι : Type*} {F : Filter ι} {K : ι → Body} {s t : ι → ℝ}

lemma lengths_zero (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0)) :
    Tendsto (fun i => s i+t i) F (𝓝 0) := by
  simpa only [add_zero] using (tendsto_nhds_of_tendsto_nhdsWithin a).add
    (tendsto_nhds_of_tendsto_nhdsWithin b)

lemma bands_ready (P Q : InteriorNormal) (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0)) :
    ∀ᶠ i in F, BandScale P (s i) ∧ BandScale Q (t i) ∧ 8*(s i+t i) < L := by
  filter_upwards [a.eventually (band_scale P),b.eventually (band_scale Q),
    (lengths_zero a b).eventually (Iio_mem_nhds (show 0 < L/8 by linarith [L_pos]))] with i p q r
  exact ⟨p,q,by linarith [show s i+t i < L/8 from r]⟩

theorem two_insertions_small (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i)) : Small F K := by
  have r := bands_ready P Q a b
  have m : Tendsto (fun i => sectorMass (K i)) F (𝓝 0) := by
    have v := ((lengths_zero a b).const_mul 50).div_const S
    rw [mul_zero,zero_div] at v
    apply tendsto_const_nhds.squeeze' v (h.mono fun _ e => sectorMass_nonneg e.1)
    filter_upwards [r,h] with i u e
    rw [le_div_iff₀ S_pos,mul_comm]
    exact (e.size u.1 u.2.1 u.2.2).2
  refine ⟨?_,m⟩
  filter_upwards [r,h,m.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < (1/28)^2))] with i u e v
  have p := pos_of_mul_pos_right (e.positive u.1 u.2.1 u.2.2) S_pos.le
  exact ⟨e.1,e.2.1,positive_small e.1 e.2.1 p v⟩

theorem two_insertions_iff (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i)) :
    Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 leading) ↔
    Tendsto (fun i => min (s i) (t i)/(s i+t i)) F (𝓝 0) := by
  have r := bands_ready P Q a b
  have u := two_insertions_small a b h
  have v := (lengths_zero a b).const_mul 194
  rw [mul_zero] at v
  rw [matched_extremizers ((u.good.and u.pos).mono fun _ e => ⟨e.1.1,e.1.2.1,e.2⟩) u.small]
  constructor
  · intro t₀
    have l := ((t₀.const_mul 50).add v).div_const (separationWeight P Q)
    rw [mul_zero,add_zero,zero_div] at l
    apply tendsto_const_nhds.squeeze' l
    · filter_upwards [r] with i q
      have f := q.1.inside.pos
      have g := q.2.1.inside.pos
      exact div_nonneg (le_min f.le g.le) (add_pos f g).le
    filter_upwards [r,h] with i q e
    rw [le_div_iff₀ (separationWeight_pos m),mul_comm]
    exact (e.fraction_bounds q.1 q.2.1 q.2.2).1
  intro t₀
  have l := ((t₀.const_mul 8).add v).div_const (weightFloor P Q)
  rw [mul_zero,add_zero,zero_div] at l
  apply tendsto_const_nhds.squeeze' l (h.mono fun _ e => dispersion_nn e.1)
  filter_upwards [r,h] with i q e
  rw [le_div_iff₀ (weightFloor_pos P Q),mul_comm]
  exact (e.fraction_bounds q.1 q.2.1 q.2.2).2

theorem smaller_insertion_sharp (m : P.angle ≠ Q.angle)
    (a : Tendsto s F (𝓝[>] 0)) (b : Tendsto t F (𝓝[>] 0))
    (h : ∀ᶠ i in F, TwoInserted (K i) P Q (s i) (t i))
    (r : Tendsto (fun i => t i/s i) F (𝓝 0) ∨ Tendsto (fun i => s i/t i) F (𝓝 0)) :
    Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 leading) := by
  apply (two_insertions_iff m a b h).mpr
  have p : ∀ᶠ i in F, 0 < s i ∧ 0 < t i :=
    (a.eventually self_mem_nhdsWithin).and (b.eventually self_mem_nhdsWithin)
  have q := p.mono fun _ e => div_nonneg (le_min e.1.le e.2.le) (add_pos e.1 e.2).le
  rcases r with r|r
  · exact tendsto_const_nhds.squeeze' r q (p.mono fun _ e =>
      div_le_div₀ e.2.le (min_le_right ..) e.1 (le_add_of_nonneg_right e.2.le))
  exact tendsto_const_nhds.squeeze' r q (p.mono fun _ e =>
    div_le_div₀ e.1.le (min_le_left ..) e.2 (le_add_of_nonneg_left e.1.le))

end Reuleaux
