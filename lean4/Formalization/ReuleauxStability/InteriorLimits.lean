import Formalization.ReuleauxStability.InradiusLimits

/-! A single inserted interval has distance asymptotic to S times
the weight at the insertion point times the length of the interval. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

def InsertedAt (K : Body) (p s : ℝ) :=
  ReuleauxPentagon K ∧ Nodes K ∧ EqOn (v (band p s)) (f₀ K) sector ∧
    W (band p s) ≤ sectorMass K ∧ sectorMass K ≤ W (band p s)+32*s^2

variable {K : ℝ → Body} {p : ℝ}

theorem inserted_family (hp : p ∈ innerSector) :
    ∃ K : ℝ → Body, ∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) p s := by
  classical
  refine ⟨fun s => if h : ∃ A, InsertedAt A p s then h.choose else triangle,?_⟩
  filter_upwards [insert_band hp] with s h
  obtain ⟨A,a,b,c,d,e,_⟩ := h
  have z : ∃ A, InsertedAt A p s := ⟨A,a,b,c,d,e⟩
  rw [dite_eq_left z]
  exact z.choose_spec

lemma inserted_mass (e : ∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) p s) :
    Tendsto (fun s => sectorMass (K s)/s) (𝓝[>] 0) (𝓝 (2*w p)) := by
  have b : Tendsto (fun s => W (band p s)/s) (𝓝[>] 0) (𝓝 (2*w p)) := band_limit continuous_w p
  have l := b.add (right_zero.const_mul 32)
  rw [mul_zero,add_zero] at l
  apply b.squeeze' l
  · filter_upwards [e,split_range] with s t q
    exact div_le_div_of_nonneg_right t.2.2.2.1 q.1.le
  filter_upwards [e,split_range] with s t q
  apply (div_le_div_of_nonneg_right t.2.2.2.2 q.1.le).trans_eq
  have y := q.1
  field_simp

lemma inserted_distance (hp : p ∈ innerSector)
    (e : ∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) p s) :
    Small (𝓝[>] 0) K ∧ Tendsto (fun s => d (K s)/s) (𝓝[>] 0) (𝓝 (S*(2*w p))) := by
  have m := inserted_mass e
  have b := m.const_mul S
  have a := matched_family (K:=K) (u:=fun s => s) (e.mono fun _ t => ⟨t.1.1,t.2.1⟩)
    tendsto_id (mul_pos (by norm_num) (w_pos hp)) m
  have h := Ioo_subset_Icc_self hp
  have r : 0 < 1+A p := by linarith [A_lower h]
  have v₀ := (band_limit (show Continuous (G p) by unfold G; fun_prop) p).div_const (1+A p)
  rw [G_diag,show 2*(S*w p*(1+A p))/(1+A p) = S*(2*w p) by field_simp] at v₀
  have t : Tendsto (fun s => linearDist (K s)/s) (𝓝[>] 0) (𝓝 (S*(2*w p))) := by
    apply v₀.squeeze' b
    · filter_upwards [e,split_range] with s z q
      obtain ⟨u,y,l,_,i,_⟩ := green_representation z.1.1 z.2.1
      have j := local_test u y l h
      rw [← actual_D z.1.1 z.2.1,i h,← z.2.2.1 h] at j
      rw [div_le_iff₀ r,div_mul_eq_mul_div,div_le_div_iff_of_pos_right q.1,mul_comm]
      exact j
    filter_upwards [e,split_range] with s z q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (actual_linear_bound z.1.1 z.2.1) q.1.le
  have y := (matched_limits ((a.good.and a.pos).mono fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩) a.small).2
  have j := (y.mul b).add t
  rw [zero_mul,zero_add] at j
  refine ⟨a,j.congr' ?_⟩
  filter_upwards [a.pos] with s l
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ (mul_pos S_pos l).ne',
    ← add_div,sub_add_cancel]

lemma inserted_midpoint (e : ∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) (L/2) s) :
    Tendsto (fun s => midpointMean (K s)/s) (𝓝[>] 0) (𝓝 ((1+S)*(2*w (L/2))/3)) := by
  have b := ((inserted_mass e).const_mul (1+S)).div_const 3
  have a := (band_limit (show Continuous (G (L/2)) by unfold G; fun_prop) (L/2)).div_const 3
  have l := S_pos
  rw [G_diag,A_half,show 2*(S*w (L/2)*(1+1/S)) = (1+S)*(2*w (L/2)) by field_simp; ring] at a
  apply a.squeeze' b
  · filter_upwards [e,split_range] with s z q
    obtain ⟨_,j,k,_,i,_⟩ := green_representation z.1.1 z.2.1
    rw [midpointMean,i half_mem,← z.2.2.1 half_mem,div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (v_nonneg j half_mem)).trans
        (le_add_of_nonneg_right (v_nonneg k half_mem))) (by norm_num)) q.1.le
  filter_upwards [e,split_range] with s z q
  obtain ⟨i,j,k,_⟩ := green_representation z.1.1 z.2.1
  rw [← mul_div_assoc,div_right_comm _ s,midpointMean,sectorMass,M]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith only [v_bound i half_mem,v_bound j half_mem,v_bound k half_mem])
    (by norm_num)) q.1.le

theorem insertion_inradius :
    ∃ K : ℝ → Body, (∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) (L/2) s ∧ 0 < d (K s)) ∧
      Tendsto (fun s => d (K s)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => excess (K s)/d (K s)) (𝓝[>] 0) (𝓝 leading) ∧
      Tendsto (fun s => (inradius (K s)-inradius triangle)/d (K s))
        (𝓝[>] 0) (𝓝 ((1+S)/(3*S))) := by
  have h : L/2 ∈ innerSector := ⟨half_pos L_pos,by linarith [L_pos]⟩
  obtain ⟨K,e⟩ := inserted_family h
  obtain ⟨a,b⟩ := inserted_distance h e
  have l := S_pos
  have m := w_pos h
  have r := family_ratios a (u:=fun s => s) tendsto_id (inserted_mass e)
    (inserted_midpoint e) b (by positivity)
  rw [show 2*w (L/2)/(S*(2*w (L/2))) = leading by field_simp; linarith [leading_mul],
    show (1+S)*(2*w (L/2))/3/(S*(2*w (L/2))) = (1+S)/(3*S) by field_simp] at r
  exact ⟨K,e.and (a.good.mono fun _ z => z.2.2),a.d_zero,r⟩

end Reuleaux
