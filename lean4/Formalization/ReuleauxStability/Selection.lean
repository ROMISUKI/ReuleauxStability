import Formalization.ReuleauxStability.SelectionScale
import Formalization.ReuleauxStability.Outward

/-! Theorem 5.2. Quantitative saturation replaces subsequence extraction
for the selection assertion. We choose one node for both scales. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real Filter
open scoped Topology

def front (A : Body) := left (μ₀ A)
def rear (A : Body) := right (μ₂ A)
def restWeight (A : Body) := W (right (μ₀ A))+W (left (μ₂ A))+W (μ₁ A)
def slack (A : Body) (s : ℝ) := allowance (front A) s + allowance (rear A) s + restWeight A

variable {A : Body} {r θ : ℝ}

lemma front_cap (h : UnitWidth A) : Half (front A) := left_cap h.defect_cap
lemma back_cap (h : UnitWidth A) : Half (rear A) := right_half (h.rotate _).defect_cap
lemma rest_nonneg (h : UnitWidth A) : 0 ≤ restWeight A :=
  add_nonneg (add_nonneg (W_nonneg (half_cap (right_half h.defect_cap)))
    (W_nonneg (half_cap (left_cap (h.rotate _).defect_cap)))) (W_nonneg (h.rotate _).defect_cap)

lemma weight_sum (h : UnitWidth A) : W (front A)+W (rear A)+restWeight A = sectorMass A := by
  unfold front rear restWeight sectorMass M
  linarith only [halves_W (μ:=μ₀ A) h.defect_cap,halves_W (μ:=μ₂ A) (h.rotate _).defect_cap]

lemma slack_bounds (h : UnitWidth A) (u : r ∈ halfSector) (v : r ≤ 1/8) :
    0 ≤ slack A r ∧ allowance (front A) r ≤ slack A r ∧ allowance (rear A) r ≤ slack A r ∧
    restWeight A ≤ slack A r := by
  have x := (saturation (front_cap h) u v).2.1
  have y := (saturation (back_cap h) u v).2.1
  unfold slack
  split_ands <;> linarith only [x,y,rest_nonneg h,sq_nonneg (discrepancy (front A) r),
    sq_nonneg (discrepancy (rear A) r)]

lemma slack_upper (h : UnitWidth A) (p : 0 < r)
    (m : (1-θ)*layerScale A ≤ nodeMass A) :
    slack A r/r^2 ≤ kappa*((layerScale A/r)^2+1-2*(1-θ)*(layerScale A/r))+
      288*r*kappa*(layerScale A/r)^2 := by
  have l : P (front A)+P (rear A) ≤ 12*sectorMass A := by
    linarith only [P_half (front_cap h),P_half (back_cap h),rest_nonneg h,weight_sum h]
  have b : 2*(1-θ)*layerScale A ≤ mass (front A)+mass (rear A) := by
    change _ ≤ min (mass (front A)) (mass (rear A)) at m
    linarith only [(le_min_iff.mp m).1,(le_min_iff.mp m).2]
  have e := weight_sum h
  rw [layer_mass h] at e l
  unfold slack allowance
  field_simp
  linarith only [e,mul_le_mul_of_nonneg_left l p.le,
    mul_le_mul_of_nonneg_left b (mul_nonneg kappa_pos.le p.le)]

variable {ι : Type*} {F : Filter ι} {K T : ι → Body} {s : ι → ℝ} {μ : ι → Measure ℝ}

def LayerLimit (F : Filter ι) (μ : ι → Measure ℝ) (s : ι → ℝ) (g : ℝ → ℝ) (p : ℝ) :=
  (∀ᶠ i in F, Integrable (outward (μ i) (s i)) rayVolume) ∧
  Tendsto (fun i => ∫ x, |outward (μ i) (s i) x-g x| ∂rayVolume) F (𝓝 0) ∧
  Tendsto (fun i => ∫ x, x*outward (μ i) (s i) x ∂rayVolume) F (𝓝 p)

def Selected (F : Filter ι) (K : ι → Body) (s : ι → ℝ) :=
  LayerLimit F (fun i => front (K i)) s (step 1) (1/2) ∧
  LayerLimit F (fun i => rear (K i)) s (step 1) (1/2) ∧
  LayerLimit F (fun i => right (μ₀ (K i))) s 0 0 ∧
  LayerLimit F (fun i => left (μ₂ (K i))) s 0 0 ∧
  LayerLimit F (fun i => left (μ₁ (K i))) s 0 0 ∧
  LayerLimit F (fun i => right (μ₁ (K i))) s 0 0

lemma scale_range (t : Tendsto s F (𝓝[>] 0)) :
    ∀ᶠ i in F, 0 < s i ∧ s i ∈ halfSector ∧ s i ≤ 1/8 := by
  filter_upwards [t.eventually (Ioo_mem_nhdsGT (half_pos L_pos)),
    t.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/8))] with i a b
  exact ⟨a.1,Ioo_subset_Icc_self a,b.2.le⟩

lemma sq_squeeze {f g : ι → ℝ} {C : ℝ} (t : Tendsto g F (𝓝 0))
    (b : ∀ᶠ i in F, f i^2 ≤ C*g i) : Tendsto f F (𝓝 0) := by
  have l := ((tendsto_const_nhds (x:=C)).mul t).sqrt
  rw [mul_zero,sqrt_zero] at l
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' l (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [b] with i e
  rw [Real.dist_eq,sub_zero,← sqrt_sq_eq_abs]; exact sqrt_le_sqrt e

lemma active_limit (t : Tendsto s F (𝓝[>] 0)) {f : ι → ℝ}
    (l : Tendsto f F (𝓝 0)) (a : ∀ᶠ i in F, Half (μ i) ∧ allowance (μ i) (s i)/s i^2 ≤ f i) :
    LayerLimit F μ s (step 1) (1/2) := by
  have b := (scale_range t).and a
  have d : Tendsto (fun i => discrepancy (μ i) (s i)/s i) F (𝓝 0) := by
    apply sq_squeeze (C:=96) l
    filter_upwards [b] with i hi
    obtain ⟨⟨p,u,v⟩,h,k⟩ := hi
    rw [div_pow]
    exact (div_le_div_of_nonneg_right (saturation h u v).2.1 (sq_nonneg _)).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left k (by norm_num))
  refine ⟨b.mono fun _ h => outward_integrable h.2.1 h.1.1,
    d.congr' (b.mono fun _ h => (outward_error h.2.1 h.1.1).symm),?_⟩
  have e := ((tendsto_const_nhds (x:=(24:ℝ))).mul l).add d
  rw [mul_zero,add_zero] at e
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' e (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [b] with i hi
  obtain ⟨⟨p,u,v⟩,h,k⟩ := hi
  rw [Real.dist_eq,outward_moment h p,div_sub' (pow_ne_zero 2 p.ne'),abs_div,
    abs_of_nonneg (sq_nonneg (s i)),div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at k
  rw [show s i^2*(1/2)=s i^2/2 by ring,add_mul,
    show discrepancy (μ i) (s i)/s i*s i^2 = s i*discrepancy (μ i) (s i) by field_simp]
  linarith only [k,(saturation h u v).2.2]

lemma inactive_limit (t : Tendsto s F (𝓝[>] 0)) {f : ι → ℝ}
    (l : Tendsto f F (𝓝 0)) (a : ∀ᶠ i in F, Half (μ i) ∧ W (μ i)/s i^2 ≤ f i) :
    LayerLimit F μ s 0 0 := by
  have b := (scale_range t).and a
  have d : Tendsto (fun i => P (μ i)/s i^2) F (𝓝 0) := by
    have e := (tendsto_const_nhds (x:=(12:ℝ))).mul l
    rw [mul_zero] at e
    apply tendsto_const_nhds.squeeze' e
    · exact a.mono fun _ h => div_nonneg (P_nonneg (half_cap h.1)) (sq_nonneg _)
    filter_upwards [a] with i h
    apply (div_le_div_of_nonneg_right (P_half h.1) (sq_nonneg _)).trans
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.2 (by norm_num)
  refine ⟨b.mono fun _ h => outward_integrable h.2.1 h.1.1,?_,
    d.congr' (b.mono fun _ h => (outward_moment h.2.1 h.1.1).symm)⟩
  apply sq_squeeze (C:=2) d
  filter_upwards [b] with i hi
  simp only [Pi.zero_apply,sub_zero,outward_mass hi.2.1 hi.1.1,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [first_lower (half_cap hi.2.1)]) (sq_nonneg _)

lemma rest_bounds (h : UnitWidth A) :
    W (right (μ₀ A)) ≤ restWeight A ∧ W (left (μ₂ A)) ≤ restWeight A ∧
    W (left (μ₁ A)) ≤ restWeight A ∧ W (right (μ₁ A)) ≤ restWeight A := by
  have u : μ₀ A ≤ box L := h.defect_cap
  have z : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have y : μ₂ A ≤ box L := (h.rotate _).defect_cap
  unfold restWeight
  split_ands <;> linarith only [halves_W z,W_nonneg (half_cap (right_half u)),
    W_nonneg (half_cap (left_cap y)),W_nonneg (half_cap (left_cap z)),W_nonneg (half_cap (right_half z))]

lemma selected_of_slack (h : Small F K) (t : Tendsto s F (𝓝[>] 0))
    (v : Tendsto (fun i => slack (K i) (s i)/s i^2) F (𝓝 0)) : Selected F K s := by
  have b := h.good.and (scale_range t)
  have k := b.mono fun _ a => slack_bounds a.1.1 a.2.2.1 a.2.2.2
  refine ⟨active_limit t v ((b.and k).mono fun _ y => ⟨front_cap y.1.1.1,
    div_le_div_of_nonneg_right y.2.2.1 (sq_nonneg _)⟩),
    active_limit t v ((b.and k).mono fun _ y => ⟨back_cap y.1.1.1,
    div_le_div_of_nonneg_right y.2.2.2.1 (sq_nonneg _)⟩),?_,?_,?_,?_⟩
  all_goals
    apply inactive_limit t v
    filter_upwards [h.good,k] with i e a
  · exact ⟨right_half e.1.defect_cap,div_le_div_of_nonneg_right
      ((rest_bounds e.1).1.trans a.2.2.2) (sq_nonneg _)⟩
  · exact ⟨left_cap (e.1.rotate _).defect_cap,div_le_div_of_nonneg_right
      ((rest_bounds e.1).2.1.trans a.2.2.2) (sq_nonneg _)⟩
  · exact ⟨left_cap (e.1.rotate _).defect_cap,div_le_div_of_nonneg_right
      ((rest_bounds e.1).2.2.1.trans a.2.2.2) (sq_nonneg _)⟩
  · exact ⟨right_half (e.1.rotate _).defect_cap,div_le_div_of_nonneg_right
      ((rest_bounds e.1).2.2.2.trans a.2.2.2) (sq_nonneg _)⟩

lemma selection_of_mass (h : Small F K)
    (m : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ᶠ i in F, (1-θ)*layerScale (K i) < nodeMass (K i))
    (t : Tendsto s F (𝓝[>] 0))
    (q : Tendsto (fun i => layerScale (K i)/s i) F (𝓝 1)) : Selected F K s := by
  apply selected_of_slack h t
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [h.good,scale_range t] with i a z
    exact hb.trans_le (div_nonneg (slack_bounds a.1 z.2.1 z.2.2).1 (sq_nonneg _))
  intro b hb
  let θ := min 1 (b/4)
  have a : 0 < θ := by unfold θ; positivity
  have v : kappa*(1^2+1-2*(1-θ)*1)+288*0*kappa*1^2 < b := by
    linarith only [hb,show θ ≤ b/4 from min_le_right ..,mul_le_of_le_one_left a.le kappa_le]
  have r := ((tendsto_const_nhds (x:=kappa)).mul (((q.pow 2).add_const 1).sub
    ((tendsto_const_nhds (x:=2*(1-θ))).mul q))).add ((((tendsto_const_nhds (x:=(288:ℝ))).mul
      (tendsto_nhds_of_tendsto_nhdsWithin t)).mul_const kappa).mul (q.pow 2))
  filter_upwards [h.good,scale_range t,m θ a (min_le_left ..),
    r.eventually (Iio_mem_nhds v)] with i w u e d
  exact (slack_upper w.1 u.1 e.le).trans_lt d

theorem matched_selection (h : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta)) :
    ∃ T : ι → Body, (∀ i, Relabel (K i) (T i)) ∧
      Selected F T (fun i => layerScale (K i)) ∧ Selected F T (fun i => distanceScale (K i)) := by
  choose T a b using fun i => best_node (K i)
  have data := h.good.mono fun i v => (a i).data v.1 v.2.1
  have e : Small F T := ⟨(h.good.and data).mono fun _ v => ⟨v.2.1,v.2.2.1,
    v.1.2.2.trans_eq v.2.2.2.2.1.symm⟩,h.small.congr' (data.mono fun _ v => v.2.2.1.symm)⟩
  have m : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ᶠ i in F, (1-θ)*layerScale (T i) < nodeMass (T i) := by
    intro θ p q
    filter_upwards [h.chosen g b p q,data] with i u v
    rwa [layerScale,v.2.2.1]
  refine ⟨T,a,selection_of_mass e m h.scale ?_,selection_of_mass e m ?_ ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [data,scale_range h.scale] with i v u
    rw [show layerScale (T i)=layerScale (K i) by rw [layerScale,v.2.2.1]; rfl,
      div_self u.1.ne']
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.good.mono fun _ u =>
      sqrt_pos.mpr (mul_pos (by norm_num) u.2.2)⟩
    simpa [distanceScale] using ((tendsto_const_nhds (x:=(2:ℝ))).mul h.d_zero).sqrt
  · have l := (h.ratio g).inv₀ one_ne_zero
    rw [inv_one] at l
    apply l.congr'
    filter_upwards [data] with i v
    rw [inv_div,layerScale,layerScale,v.2.2.1]

theorem theorem_5_2 (K : ℕ → Body) (h : ∀ i, UnitWidth (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    limsup (fun i => (gain (K i) : EReal)) atTop ≤ beta ∧
    (Tendsto (fun i => gain (K i)) atTop (𝓝 beta) →
      ∃ (g : ℕ → Motion) (T : ℕ → Body),
        (∀ᶠ i in atTop, Nodes (moved (K i) (g i)) ∧ dist (moved (K i) (g i)) triangle ≤ 245*d (K i)) ∧
        (∀ i, Relabel (moved (K i) (g i)) (T i)) ∧
        Selected atTop T (fun i => layerScale (moved (K i) (g i))) ∧
        Selected atTop T (fun i => distanceScale (K i))) := by
  refine ⟨second_limsup K h p t,fun y => ?_⟩
  obtain ⟨g,a,_⟩ := first_order_extremizers K h p t
  let U := fun i => moved (K i) (g i)
  have b : Small atTop U := by
    refine ⟨a.mono fun i hi => ⟨(h i).move _,hi.1,(p i).trans_eq (orbit_invariant ..).symm⟩,?_⟩
    have l := (tendsto_const_nhds (x:=245*π)).mul t
    rw [mul_zero] at l
    apply tendsto_const_nhds.squeeze' l (Eventually.of_forall fun i => sectorMass_nonneg ((h i).move _))
    filter_upwards [a] with i w
    exact (actual_mass_bound ((h i).move _) w.1).trans
      ((mul_le_mul_of_nonneg_left w.2 pi_pos.le).trans_eq (by ring))
  have c : Tendsto (fun i => gain (U i)) atTop (𝓝 beta) := by
    simpa only [U,gain,moved_excess,d,orbit_invariant] using y
  obtain ⟨T,r,u,v⟩ := matched_selection b c
  exact ⟨g,T,a,r,u,by simpa only [U,distanceScale,d,orbit_invariant] using v⟩

end Reuleaux
