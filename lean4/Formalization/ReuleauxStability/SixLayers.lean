import Formalization.ReuleauxStability.LayerEnergy

/-! Lemma 4.1. In sector order the two halves of each sector occupy
consecutive indices. The pairs incident at switches are (0,5), (2,1)
and (4,3). -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

def six (K : Body) : Fin 6 → Measure ℝ :=
  ![left (μ₀ K),right (μ₀ K),left (μ₁ K),right (μ₁ K),left (μ₂ K),right (μ₂ K)]

variable {A : Body} {K : ℕ → Body} {s : ℕ → ℝ} {g : Fin 6 → ℝ → ℝ}
  {μ ν : ℕ → Measure ℝ} {f k : ℝ → ℝ}

lemma six_half (h : UnitWidth A) (i : Fin 6) : Half (six A i) := by
  have a : μ₀ A ≤ box L := h.defect_cap
  have b : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have c : μ₂ A ≤ box L := (h.rotate _).defect_cap
  fin_cases i
  · exact left_cap a
  · exact right_half a
  · exact left_cap b
  · exact right_half b
  · exact left_cap c
  · exact right_half c

lemma sum_six (F : Fin 6 → ℝ) :
    ∑ i, F i = F 0+F 1+(F 2+F 3)+(F 4+F 5) := by
  simp [Fin.sum_univ_succ]
  ring

lemma six_weight (h : UnitWidth A) : ∑ i, W (six A i) = sectorMass A := by
  rw [sum_six]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (halves_W (μ:=μ₀ A) h.defect_cap)
    (halves_W (μ:=μ₁ A) (h.rotate _).defect_cap)) (halves_W (μ:=μ₂ A) (h.rotate _).defect_cap)

lemma six_size (h : UnitWidth A) (i : Fin 6) : W (six A i) ≤ layerScale A^2 := by
  have t := Finset.single_le_sum (f:=fun j => W (six A j))
    (fun j _ => W_nonneg (half_cap (six_half h j))) (Finset.mem_univ i)
  rw [six_weight h,layer_mass h] at t
  exact t.trans (mul_le_of_le_one_left (sq_nonneg _) kappa_le)

lemma six_cost (h : UnitWidth A) {R : ℝ} (p : 0 < layerScale A)
    (q : R*layerScale A ∈ halfSector) (b : R*layerScale A ≤ 1/8) :
    (1-2*R*layerScale A)*(∑ i, P (core (six A i) (R*layerScale A))/layerScale A^2) ≤ 1 := by
  rw [← Finset.sum_div,← mul_div_assoc,div_le_iff₀ (pow_pos p 2),one_mul,Finset.mul_sum]
  calc
    _ ≤ ∑ i, 2*S*W (six A i) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [((cut_at (six_half h i) q).weights le_rfl b).2]
    _ = _ := by rw [← Finset.mul_sum,six_weight h,layer_sq h]

lemma balance_limit (a : TightLayer (fun n => left (μ n)) s f)
    (b : TightLayer (fun n => right (ν n)) s k)
    (e : ∀ᶠ n in atTop, μ n ≤ box L ∧ ν n ≤ box L ∧ Join (ν n) (μ n) ∧ W (μ n)+W (ν n) ≤ s n^2) :
    mass (distribution f) = mass (distribution k) := by
  have t := (a.mass_tendsto.sub b.mass_tendsto).abs
  have u := (tendsto_nhds_of_tendsto_nhdsWithin a.scale).const_mul 24
  rw [mul_zero] at u
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto t u
  filter_upwards [e,scale_range a.scale] with n v l
  rw [← sub_div,abs_div,abs_of_pos l.1,div_le_iff₀ l.1]
  linarith only [node_balance v.1 v.2.1 v.2.2.1,v.2.2.2]

lemma interaction_halves_le {τ : Measure ℝ} (a : τ ≤ box L) :
    interaction (left τ)+interaction (right τ) ≤ interaction τ := by
  have i := half_cap (left_cap a)
  have j := half_cap (right_half a)
  have e := interaction_add i (rev_cap j)
  rw [halves,rev_interaction j] at e
  exact e.symm ▸ le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (integral_nonneg_of_ae ((ae_sector (rev_cap j)).mono fun _ hx => v_nonneg i hx)))

lemma six_loss (h : UnitWidth A) :
    (∑ i, interaction (six A i)) ≤ loss A ∧
    loss A ≤ (∑ i, interaction (six A i))+576*layerScale A^4 := by
  have a : μ₀ A ≤ box L := h.defect_cap
  have b : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have c : μ₂ A ≤ box L := (h.rotate _).defect_cap
  rw [sum_six,loss,Q]
  change interaction (left (μ₀ A))+interaction (right (μ₀ A))+
      (interaction (left (μ₁ A))+interaction (right (μ₁ A)))+
      (interaction (left (μ₂ A))+interaction (right (μ₂ A))) ≤ _ ∧
    _ ≤ interaction (left (μ₀ A))+interaction (right (μ₀ A))+
      (interaction (left (μ₁ A))+interaction (right (μ₁ A)))+
      (interaction (left (μ₂ A))+interaction (right (μ₂ A)))+_
  refine ⟨add_le_add (add_le_add (interaction_halves_le a) (interaction_halves_le b))
    (interaction_halves_le c),?_⟩
  have e : sectorMass A ≤ layerScale A^2 := by
    rw [layer_mass h]; exact mul_le_of_le_one_left (sq_nonneg _) kappa_le
  have z := pow_le_pow_left₀ (sectorMass_nonneg h) e 2
  unfold sectorMass M at z
  linarith only [halves_interaction a,halves_interaction b,halves_interaction c,z,
    mul_nonneg (W_nonneg a) (W_nonneg b),mul_nonneg (W_nonneg a) (W_nonneg c),
    mul_nonneg (W_nonneg b) (W_nonneg c)]

def LayerData (K : ℕ → Body) (g : Fin 6 → ℝ → ℝ) :=
  (∀ i, IsFiniteMeasure (distribution (g i)) ∧ Integrable (fun x => x) (distribution (g i))) ∧
  mass (distribution (g 0)) = mass (distribution (g 5)) ∧
  mass (distribution (g 2)) = mass (distribution (g 1)) ∧
  mass (distribution (g 4)) = mass (distribution (g 3)) ∧
  (∑ i, P (distribution (g i))) ≤ 1 ∧
  Tendsto (fun n => loss (K n)/layerScale (K n)^3) atTop (𝓝 (∑ i, I (distribution (g i))))

theorem layer_data (h : Small atTop K)
    (l : ∀ i, WeakStar (fun n => outward (six (K n) i) (layerScale (K n))) (g i)) :
    LayerData K g := by
  have a (i : Fin 6) : TightLayer (fun n => six (K n) i) (fun n => layerScale (K n)) (g i) :=
    ⟨⟨h.good.mono fun _ w => six_half w.1 i,h.scale,l i⟩,h.good.mono fun _ w => six_size w.1 i⟩
  have b := h.good.mono fun n w => green_representation w.1 w.2.1
  have e : ∀ᶠ n in atTop, W (μ₀ (K n))+W (μ₁ (K n))+W (μ₂ (K n)) ≤ layerScale (K n)^2 :=
    h.good.mono fun n w => (layer_mass w.1).trans_le (mul_le_of_le_one_left (sq_nonneg _) kappa_le)
  refine ⟨fun i => ⟨(a i).finite,(a i).integrable⟩,
    balance_limit (μ:=μ₀ ∘ K) (ν:=μ₂ ∘ K) (a 0) (a 5) ?_,
    balance_limit (μ:=μ₁ ∘ K) (ν:=μ₀ ∘ K) (a 2) (a 1) ?_,
    balance_limit (μ:=μ₂ ∘ K) (ν:=μ₁ ∘ K) (a 4) (a 3) ?_,?_,?_⟩
  · filter_upwards [b,e] with n w t
    exact ⟨w.1,w.2.2.1,w.2.2.2.1.2.2,by simp only [Function.comp_apply]; linarith [W_nonneg w.2.1]⟩
  · filter_upwards [b,e] with n w t
    exact ⟨w.2.1,w.1,w.2.2.2.1.1,by simp only [Function.comp_apply]; linarith [W_nonneg w.2.2.1]⟩
  · filter_upwards [b,e] with n w t
    exact ⟨w.2.2.1,w.2.1,w.2.2.2.1.2.1,by simp only [Function.comp_apply]; linarith [W_nonneg w.1]⟩
  · apply le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ => (a i).first_moment)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R p
    have z := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_nhds_of_tendsto_nhdsWithin h.scale).const_mul (2*R))
    have t := z.mul (tendsto_finsetSum Finset.univ fun i _ => (a i).P_limit R)
    rw [mul_zero,sub_zero,one_mul] at t
    apply le_of_tendsto t
    filter_upwards [h.good,scaled_inside h.scale p] with n w q
    exact six_cost w.1 q.1 q.2.1 q.2.2
  have t := tendsto_finsetSum Finset.univ fun i _ => (a i).green_energy
  have u := t.add ((tendsto_nhds_of_tendsto_nhdsWithin h.scale).const_mul 576)
  rw [mul_zero,add_zero] at u
  apply t.squeeze' u
  · filter_upwards [h.good,scale_range h.scale] with n w p
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (six_loss w.1).1 (pow_nonneg p.1.le 3)
  filter_upwards [h.good,scale_range h.scale] with n w p
  rw [← Finset.sum_div,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (pow_pos p.1 3)]
  linarith only [(six_loss w.1).2]

theorem matched_compactness (h : Small atTop K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Fin 6 → ℝ → ℝ,
      (∀ i, WeakStar (fun n => outward (six (K (φ n)) i) (layerScale (K (φ n)))) (g i)) ∧
      LayerData (K ∘ φ) g := by
  obtain ⟨φ,p,g,l⟩ := weak_subsequence (six ∘ K) (layerScale ∘ K)
    ((h.good.and (scale_range h.scale)).mono fun _ w =>
      ⟨w.2.1,fun i => ⟨six_half w.1.1 i,six_size w.1.1 i⟩⟩)
  exact ⟨φ,p,g,l,layer_data ⟨p.tendsto_atTop.eventually h.good,h.small.comp p.tendsto_atTop⟩ l⟩

theorem lemma_4_1 (K : ℕ → Body) (h : ∀ i, UnitWidth (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    ∃ m : ℕ → Motion, let U := fun i => moved (K i) (m i);
      (∀ᶠ i in atTop, Nodes (U i) ∧ dist (U i) triangle ≤ 245*d (K i)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Fin 6 → ℝ → ℝ,
        (∀ i, WeakStar (fun n => outward (six (U (φ n)) i) (layerScale (U (φ n)))) (g i)) ∧
        LayerData (U ∘ φ) g := by
  obtain ⟨m,a,_⟩ := first_order_extremizers K h p t
  refine ⟨m,a,matched_compactness (K:=fun i => moved (K i) (m i)) ?_⟩
  refine ⟨a.mono fun i hi => ⟨(h i).move _,hi.1,(p i).trans_eq (orbit_invariant ..).symm⟩,?_⟩
  have l := (tendsto_const_nhds (x:=245*π)).mul t
  rw [mul_zero] at l
  apply tendsto_const_nhds.squeeze' l (Eventually.of_forall fun i => sectorMass_nonneg ((h i).move _))
  filter_upwards [a] with i w
  exact (actual_mass_bound ((h i).move _) w.1).trans
    ((mul_le_mul_of_nonneg_left w.2 pi_pos.le).trans_eq (by ring))

end Reuleaux
