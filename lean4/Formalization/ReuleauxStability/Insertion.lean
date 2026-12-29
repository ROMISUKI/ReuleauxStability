import Formalization.ReuleauxStability.InsertionArcs
import Formalization.ReuleauxStability.FirstOrder

/-! Prescribed first-order concentration on the closed first sector. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Filter Set Real
open scoped Topology

def offCentre (K : Body) (p : ℝ) := dev (μ₀ K) p+4*(E (μ₁ K)+E (μ₂ K))
def bandLoss (p s : ℝ) :=
  (1+A p)*(S*W (band p s))-v (band p s) p+128*S*s^2

variable {K : Body} {p s x y δ : ℝ}

lemma offCentre_nn (h : UnitWidth K) (p : ℝ) : 0 ≤ offCentre K p :=
  add_nonneg (dev_nn h.defect_cap p) (mul_nonneg (by norm_num)
    (add_nonneg (E_nn (h.rotate _).defect_cap) (E_nn (h.rotate _).defect_cap)))

lemma chart_cost_le (h : UnitWidth K) (hp : p ∈ sector) :
    cost (μ₀ K) (μ₁ K) (μ₂ K) p ≤ offCentre K p := by
  have i : μ₀ K ≤ box L := h.defect_cap
  have j : μ₁ K ≤ box L := (h.rotate _).defect_cap
  have k : μ₂ K ≤ box L := (h.rotate _).defect_cap
  apply (cost_walk i j k hp).1.trans
  unfold walk offCentre
  linarith only [dev_le j zero_mem,dev_le k L_mem,
    mul_le_mul_of_nonneg_right (show p ≤ 2 by linarith [hp.2,L_small]) (E_nn k),
    mul_le_mul_of_nonneg_right (show L-p ≤ 2 by linarith [hp.1,L_small]) (E_nn j)]

lemma offCentre_move (h : UnitWidth K) (x y : ℝ) :
    offCentre K x ≤ offCentre K y + |x-y| * (S*sectorMass K) := by
  have u : μ₀ K ≤ box L := h.defect_cap
  have j : μ₁ K ≤ box L := (h.rotate _).defect_cap
  have k : μ₂ K ≤ box L := (h.rotate _).defect_cap
  rw [sectorMass,← total_eq,total,offCentre,offCentre]
  linarith only [(dev_triangle u x y).1,
    mul_nonneg (abs_nonneg (x-y)) (add_nonneg (E_nn j) (E_nn k))]

lemma twoEnds_small (hx : x ∈ Icc 0 (4*s)) (hy : y ∈ Icc 0 (4*s)) (b : 8*s < L) :
    x ∈ sector ∧ y ∈ sector ∧ x+y < L ∧ twoEnds x y ≤ box L ∧ W (twoEnds x y) ≤ 16*s^2 := by
  have a : x ∈ sector := ⟨hx.1,by linarith [hx.2,L_pos]⟩
  have c : y ∈ sector := ⟨hy.1,by linarith [hy.2,L_pos]⟩
  have l : x+y < L := by linarith [hx.2,hy.2]
  refine ⟨a,c,l,twoEnds_cap a c l.le,?_⟩
  rw [(twoEnds_integrals a c).2.2]
  linarith [box_weight_le a,box_weight_le c,pow_le_pow_left₀ hx.1 hx.2 2,
    pow_le_pow_left₀ hy.1 hy.2 2]

theorem insert_band (hp : p ∈ innerSector) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ K : Body, ReuleauxPentagon K ∧ Nodes K ∧
      EqOn (v (band p s)) (f₀ K) sector ∧ W (band p s) ≤ sectorMass K ∧
      sectorMass K ≤ W (band p s)+32*s^2 ∧ offCentre K p ≤ bandLoss p s := by
  filter_upwards [insertion_range hp] with s hs
  obtain ⟨q,a,b,l,m,i,k⟩ := hs
  obtain ⟨u,r,j,t,hu,hr,hj,ht,f,e,g,y⟩ := shifts_exist
    (show 4*s ∈ sector from ⟨by linarith,by linarith⟩) m i k
  obtain ⟨u',r',ur,h₁,c₁⟩ := twoEnds_small (Ioc_subset_Icc_self hu) hr l
  obtain ⟨j',t',jt,h₂,c₂⟩ := twoEnds_small hj (Ioc_subset_Icc_self ht) l
  have h₀ : band p s ≤ box L := Measure.restrict_mono (Ioc_subset_Ioc a.le b.le) le_rfl
  have mat : Matched (band p s) (twoEnds u r) (twoEnds j t) := by
    obtain ⟨u₁,u₂,_⟩ := twoEnds_integrals u' r'
    obtain ⟨t₁,t₂,_⟩ := twoEnds_integrals j' t'
    exact ⟨e.trans u₁.symm,u₂.trans (g.trans t₁.symm),t₂.trans y.symm⟩
  obtain ⟨K,R⟩ := green_realization h₀ h₁ h₂ mat
  have pent := inserted_pentagon ⟨a,by linarith⟩ ⟨by linarith,b⟩ q u' r' j' t' ur jt f R
  obtain ⟨h,_,_,_,v₀,_⟩ := green_representation R.1 R.2.1
  have eq := v₀.trans R.2.2.1.symm
  have we := (potential_eq h h₀ eq).1
  have M' := (R.identities h₀ h₁ h₂).1
  unfold M at M'
  refine ⟨K,pent,R.2.1,R.2.2.1,by linarith [W_nonneg h₁,W_nonneg h₂],
    by linarith,?_⟩
  have m₁ := (potential_bounds h (Ioo_subset_Icc_self hp)).2
  rw [eq (Ioo_subset_Icc_self hp),E,we] at m₁
  have j₁ : W (μ₁ K)+W (μ₂ K) ≤ 32*s^2 := by
    unfold sectorMass M at M'
    linarith
  unfold offCentre E bandLoss
  linarith only [m₁,mul_le_mul_of_nonneg_left j₁ S_pos.le]

lemma band_loss_limit (p : ℝ) :
    Tendsto (fun s => bandLoss p s/s) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x:=(1+A p)*S)).mul (band_limit continuous_w p)).sub
    (band_limit (show Continuous (G p) by unfold G; fun_prop) p)
  have e := h.add ((tendsto_const_nhds (x:=128*S)).mul right_zero)
  rw [G_diag,show (1+A p)*S*(2*w p)-2*(S*w p*(1+A p))+128*S*0=0 by ring] at e
  apply e.congr'
  filter_upwards [split_range] with s hs
  dsimp only [bandLoss,v,W]
  have q := hs.1
  field_simp

lemma close_interior (hp : p ∈ innerSector) (d : 0 < δ) :
    ∃ K : Body, ReuleauxPentagon K ∧ Nodes K ∧ 0 < sectorMass K ∧ sectorMass K < δ ∧
      offCentre K p < δ*(S*sectorMass K) := by
  have m : Tendsto (fun s => W (band p s)/s) (𝓝[>] 0) (𝓝 (2*w p)) :=
    band_limit continuous_w _
  have n : Tendsto (fun s => W (band p s)+32*s^2) (𝓝[>] 0) (𝓝 0) := by
    have e := (m.mul right_zero).add ((tendsto_const_nhds (x:=(32:ℝ))).mul (right_zero.pow 2))
    norm_num at e
    apply e.congr'
    filter_upwards [split_range] with s hs
    rw [div_mul_cancel₀ _ hs.1.ne']
  have w := w_pos hp
  have u := mul_pos d (mul_pos S_pos w)
  obtain ⟨s,⟨q,_⟩,⟨K,k,e,_,a,b,c⟩,j,i,z⟩ :=
    (split_range.and ((insert_band hp).and ((m.eventually (Ioi_mem_nhds
      (show Reuleaux.w p < 2*Reuleaux.w p by linarith))).and
        ((n.eventually (Iio_mem_nhds d)).and ((band_loss_limit p).eventually (Iio_mem_nhds u)))))).exists
  have r := (lt_div_iff₀ q).mp (show Reuleaux.w p < W (band p s)/s from j)
  have l := (div_lt_iff₀ q).mp (show bandLoss p s/s < δ*(S*Reuleaux.w p) from z)
  refine ⟨K,k,e,((mul_pos w q).trans r).trans_le a,b.trans_lt i,c.trans_lt ?_⟩
  rw [mul_assoc δ,mul_assoc S] at l
  exact l.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (r.trans_le a) S_pos) d)

lemma close_sector (hp : p ∈ sector) (d : 0 < δ) :
    ∃ K : Body, ReuleauxPentagon K ∧ Nodes K ∧ 0 < sectorMass K ∧ sectorMass K < δ ∧
      offCentre K p < δ*(S*sectorMass K) := by
  have cl : p ∈ closure innerSector := by rw [innerSector,closure_Ioo L_pos.ne]; exact hp
  obtain ⟨y,hy,b⟩ := Metric.mem_closure_iff.mp cl (δ/2) (half_pos d)
  rw [Real.dist_eq] at b
  obtain ⟨K,h,n,q,m,e⟩ := close_interior hy (half_pos d)
  refine ⟨K,h,n,q,by linarith,?_⟩
  linarith only [e,offCentre_move h.1 p y,mul_lt_mul_of_pos_right b (mul_pos S_pos q)]

end Reuleaux
