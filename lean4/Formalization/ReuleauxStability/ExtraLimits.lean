import Formalization.ReuleauxStability.ExtraStrips
import Formalization.ReuleauxStability.EndpointTail

/-! Two full incident intervals and a cubic change in total weight
preserve the first-order distance and both six-layer limits. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

variable {μ : Measure ℝ} {s t z m : ℝ}

lemma ExtraData.tail (h : ExtraData μ z s) (t : ℝ) :
    tailWeight (extendedBody μ z) t = 2*(W μ-W (core μ t)) + W (oppositeStrips μ z) := by
  have a := tail_split h.realizes.1 t
  rw [h.total,incident,h.measures.1,h.measures.2.2,rev_rev] at a
  linarith

lemma ExtraData.linear (h : ExtraData μ z s) (p : s ∈ sector) (u : box s ≤ μ) :
    splitTrial s ≤ linearDist (extendedBody μ z) := by
  have e := common_depth (green_fit h.cap h.other (rev_cap h.cap))
    (v_nonneg h.other half_mem) p
  rw [rev_v,sub_sub_cancel] at e
  have i : v (box s) s ≤ v μ s := integral_mono_measure u
    ((ae_sector h.cap).mono fun _ x => G_nonneg p x) (integrable_sector h.cap (by unfold G; fun_prop))
  rw [box_after p le_rfl,trial_eq p] at i
  rw [(h.realizes.identities h.cap h.other (rev_cap h.cap)).2.2.2]
  apply le_of_mul_le_mul_right _ (show 0 < 1+sin s by linarith [sin_nonneg p])
  linarith

lemma filled_node {K : Body} (h : μ ≤ box L) (p : s ∈ halfSector) (u : box s ≤ μ)
    (a : μ₀ K = μ) (b : μ₂ K = rev μ) : s ≤ nodeMass K := by
  rw [nodeMass,a,b]
  have i : box s ≤ left μ := by
    calc
      _ = (box s).restrict (Iic (L/2)) := (core_eq_of_cap le_rfl p.2).symm
      _ ≤ _ := Measure.restrict_mono_measure u _
  have j : box s ≤ right (rev μ) := by
    have l := rev_right_strip (half_sector p)
    have a : rightStrip s ≤ (rev μ).restrict (Iic (L/2))ᶜ := by
      calc
        _ = (rightStrip s).restrict (Iic (L/2))ᶜ := by
          symm
          apply Measure.restrict_eq_self_of_ae_mem
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact show ¬ x ≤ L/2 by linarith [hx.1,p.2]
        _ ≤ _ := Measure.restrict_mono_measure
          (l.symm.trans_le (Measure.map_mono u (by fun_prop : Measurable (fun x => L-x)))) _
    rw [← l] at a
    exact (rev_rev (box s)).symm.trans_le (Measure.map_mono a (by fun_prop))
  have := cap_finite (left_cap h)
  have := cap_finite (right_half (rev_cap h))
  conv_lhs => rw [← mass_box p.1]
  exact le_min (ENNReal.toReal_mono (measure_ne_top _ _) (i _))
    (ENNReal.toReal_mono (measure_ne_top _ _) (j _))

def extension (U : ℝ → Measure ℝ) (Z : ℝ → ℝ) (s : ℝ) := extendedBody (U s) (Z s)

structure ExtraFamily (U : ℝ → Measure ℝ) (Z : ℝ → ℝ) (m : ℝ) : Prop where
  data : ∀ᶠ s in 𝓝[>] (0:ℝ), ExtraData (U s) (Z s) s
  filled : ∀ᶠ s in 𝓝[>] (0:ℝ), box s ≤ U s
  change : Tendsto (fun s => (sectorMass (extension U Z s)-2*W (box s))/s^3)
    (𝓝[>] 0) (𝓝 m)

variable {U : ℝ → Measure ℝ} {Z : ℝ → ℝ}

lemma scaled_self : Tendsto (fun s : ℝ => s/s) (𝓝[>] 0) (𝓝 1) :=
  tendsto_const_nhds.congr' (split_range.mono fun _ p => (div_self p.1.ne').symm)

lemma ExtraFamily.mass_limit (h : ExtraFamily U Z m) :
    Tendsto (fun s => sectorMass (extension U Z s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
  have w := scaled_box_weight (split_range.mono fun _ p => p.1.le) scaled_self
  have e := ((cubic_to_square h.change).add ((cubic_to_square w).const_mul 2)).add_const kappa
  rw [mul_zero,add_zero,zero_add] at e
  apply e.congr'
  filter_upwards [split_range] with s hs
  have p := hs.1
  field_simp
  ring

lemma ExtraFamily.small (h : ExtraFamily U Z m) : Small (𝓝[>] 0) (extension U Z) :=
  matched_family (h.data.mono fun _ v => ⟨v.realizes.1,v.realizes.2.1⟩)
    (u:=fun s => s^2) (tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.pow 2,
      split_range.mono fun _ p => pow_pos p.1 2⟩) kappa_pos h.mass_limit

lemma trial_limit : Tendsto (fun s => splitTrial s/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply remainder_limit (C:=5)
  filter_upwards [split_range] with s h
  obtain ⟨i,j⟩ := abs_le.mp (trial_taylor h.2.1 h.2.2)
  rw [div_sub' (pow_ne_zero 2 h.1.ne'),abs_div,abs_of_pos (pow_pos h.1 2),
    div_le_iff₀ (pow_pos h.1 2)]
  have e := pow_le_pow_of_le_one h.1.le h.2.2 (by decide : 3 ≤ 4)
  have p := pow_pos h.1 3
  exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_left p.le kappa_le],
    by linarith [mul_pos kappa_pos p]⟩

lemma ExtraFamily.distance (h : ExtraFamily U Z m) :
    Tendsto (fun s => d (extension U Z s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have u := h.mass_limit.const_mul S
  rw [show S*kappa = 1/2 by rw [kappa]; have := S_pos; field_simp] at u
  have t : Tendsto (fun s => linearDist (extension U Z s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
    apply trial_limit.squeeze' u
    · filter_upwards [h.data,h.filled,split_range] with s a b p
      exact div_le_div_of_nonneg_right (a.linear p.2.1 b) (sq_nonneg _)
    filter_upwards [h.small.good] with s a
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (actual_linear_bound a.1 a.2.1) (sq_nonneg _)
  have b := (h.small.first.2.mul u).add t
  rw [zero_mul,zero_add] at b
  apply b.congr'
  filter_upwards [h.small.pos] with s p
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ (mul_pos S_pos p).ne',← add_div,sub_add_cancel]

theorem filled_selection {K : ℝ → Body} (h : Small (𝓝[>] 0) K)
    (m : Tendsto (fun s => sectorMass (K s)/s^2) (𝓝[>] 0) (𝓝 kappa))
    (d₀ : Tendsto (fun s => d (K s)/s^2) (𝓝[>] 0) (𝓝 (1/2)))
    (f : ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ nodeMass (K s)) :
    Selected (𝓝[>] 0) K (fun s => layerScale (K s)) ∧
    Selected (𝓝[>] 0) K (fun s => distanceScale (K s)) := by
  have l := (m.const_mul (2*S)).sqrt
  rw [kappa,mul_one_div_cancel (by linarith [S_pos] : 2*S ≠ 0),sqrt_one] at l
  have t : Tendsto (fun s => layerScale (K s)/s) (𝓝[>] 0) (𝓝 1) := by
    apply l.congr'
    filter_upwards [split_range,h.good] with s p a
    rw [← mul_div_assoc,sqrt_div (mul_nonneg (by linarith [S_pos]) (sectorMass_nonneg a.1)),
      sqrt_sq p.1.le]
    rfl
  have a (θ : ℝ) (p : 0 < θ) (_q : θ ≤ 1) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), (1-θ)*layerScale (K s) < nodeMass (K s) := by
    filter_upwards [f,split_range,
      (t.const_mul (1-θ)).eventually (Iio_mem_nhds (show (1-θ)*1 < 1 by linarith))] with s v i b
    rw [← mul_div_assoc,div_lt_iff₀ i.1,one_mul] at b
    exact b.trans_le v
  refine ⟨selection_of_mass h a h.scale ?_,selection_of_mass h a ?_ ?_⟩
  · exact tendsto_const_nhds.congr' ((scale_range h.scale).mono fun _ p =>
      (div_self p.1.ne').symm)
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.good.mono fun _ y =>
      sqrt_pos.mpr (mul_pos (by norm_num) y.2.2)⟩
    simpa [distanceScale] using (h.d_zero.const_mul 2).sqrt
  have j := t.div (scale_limit d₀) one_ne_zero
  rw [div_one] at j
  exact j.congr' (split_range.mono fun _ p => div_div_div_cancel_right₀ p.1.ne' _ _)

theorem ExtraFamily.selected (h : ExtraFamily U Z m) :
    Selected (𝓝[>] 0) (extension U Z) (fun s => layerScale (extension U Z s)) ∧
    Selected (𝓝[>] 0) (extension U Z) (fun s => distanceScale (extension U Z s)) := by
  apply filled_selection h.small h.mass_limit h.distance
  filter_upwards [h.data,h.filled,Ioo_mem_nhdsGT (half_pos L_pos)] with s v f i
  exact filled_node v.cap (Ioo_subset_Icc_self i) f v.measures.1 v.measures.2.2

theorem split_small : Small (𝓝[>] 0) splitBody :=
  matched_family (split_range.mono fun s h => ⟨split_width s,(split_data h.2.1).2.1⟩)
    (u:=fun s => s^2) (tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.pow 2,
      split_range.mono fun _ p => pow_pos p.1 2⟩) kappa_pos split_mass_limit

theorem split_selected :
    Selected (𝓝[>] 0) splitBody (fun s => layerScale (splitBody s)) ∧
    Selected (𝓝[>] 0) splitBody (fun s => distanceScale (splitBody s)) := by
  apply filled_selection split_small split_mass_limit split_distance_limit
  filter_upwards [split_range,Ioo_mem_nhdsGT (half_pos L_pos)] with s h i
  obtain ⟨a,_,b⟩ := split_measures h.2.1
  exact filled_node (box_cap h.2.1) (Ioo_subset_Icc_self i) le_rfl a b

lemma ExtraFamily.radius (h : ExtraFamily U Z m) (R : ℝ) :
    Tendsto (fun s => R*distanceScale (extension U Z s)) (𝓝[>] 0) (𝓝 0) := by
  simpa [distanceScale] using (h.small.d_zero.const_mul 2).sqrt.const_mul R

lemma ExtraFamily.outer (h : ExtraFamily U Z m) {R : ℝ} (p : 1 < R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ R*distanceScale (extension U Z s) := by
  have l := (scale_limit h.distance).const_mul R
  rw [mul_one] at l
  filter_upwards [l.eventually (Ioi_mem_nhds p),split_range] with s a q
  rw [← mul_div_assoc,lt_div_iff₀ q.1,one_mul] at a
  exact a.le

lemma ExtraFamily.tail_at (h : ExtraFamily U Z m) {R : ℝ}
    (a : ∀ᶠ s in 𝓝[>] (0:ℝ), core (U s) (R*distanceScale (extension U Z s)) = box s) :
    Tendsto (fun s => tailEvent (extension U Z s) 0 (R*distanceScale (extension U Z s))/s)
      (𝓝[>] 0) (𝓝 (m/kappa)) := by
  apply tail_limit (h.small.good.mono fun _ y => y.1) h.mass_limit (h.radius R)
  apply h.change.congr'
  filter_upwards [h.data,a] with s e b
  unfold extension at b ⊢
  rw [e.tail,e.total,b]
  ring

end Reuleaux
