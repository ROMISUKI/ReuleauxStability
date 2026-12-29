import Formalization.ReuleauxStability.InteriorLimits

/-! The two pentagons in the introduction. At a fixed interior normal
the compensating sectors have weight O(s²). Every switch touches one
of those sectors, so no switch can carry both required layers. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

variable {p s : ℝ} {A T : Body}

lemma InsertedAt.node_bound (h : InsertedAt A p s) (q : 0 < s) (a : 0 < p-s)
    (b : p+s < L) (r : Relabel A T) : nodeMass T ≤ 84*s := by
  obtain ⟨u,v',t,_,e,_⟩ := green_representation h.1.1 h.2.1
  have c : band p s ≤ box L := Measure.restrict_mono (Ioc_subset_Ioc a.le b.le) le_rfl
  have eq := (potential_eq u c (e.trans h.2.2.1.symm)).1
  have y : W (μ₁ A)+W (μ₂ A) ≤ 32*s^2 := by
    have l := h.2.2.2.2
    rw [sectorMass,M,eq] at l
    linarith
  have m (μ : Measure ℝ) (k : μ ≤ box L) (i : W μ ≤ 32*s^2) : mass μ ≤ 84*s := by
    have j : √(W μ) ≤ 6*s := (sqrt_le_iff).mpr ⟨by positivity,by linarith [sq_nonneg s]⟩
    linarith only [mass_sqrt k,j]
  have l := half_cap (left_cap v')
  have d := half_cap (right_half v')
  have f := half_cap (left_cap t)
  have g := half_cap (right_half t)
  have n := halves_W v'
  have o := halves_W t
  rw [nodeMass]
  rcases r with rfl|rfl|rfl
  · exact (min_le_right ..).trans (m _ g (by linarith [W_nonneg v',W_nonneg f]))
  · rw [(cycle_measures A).1]
    exact (min_le_left ..).trans (m _ f (by linarith [W_nonneg v',W_nonneg g]))
  rw [(cycle_measures (arc₂ A)).1,(cycle_measures A).2.2]
  exact (min_le_left ..).trans (m _ l (by linarith [W_nonneg t,W_nonneg d]))

theorem inserted_not_sharp {K : ℝ → Body} (hp : p ∈ innerSector)
    (e : ∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) p s) :
    ¬ Tendsto (fun s => gain (K s)) (𝓝[>] 0) (𝓝 beta) := by
  intro g
  choose T r m using fun s => best_node (K s)
  have u := (inserted_distance hp e).1
  have b := u.chosen g m (θ:=1/2) (by norm_num) (by norm_num)
  have v := w_pos hp
  have l := (inserted_mass e).eventually (Ioi_mem_nhds (show w p < 2*w p by linarith))
  obtain ⟨s,h,j,k,y,o⟩ := (e.and ((insertion_range hp).and (b.and (l.and
    (Ioo_mem_nhdsGT (show 0 < w p/168^2 by positivity)))))).exists
  have i : layerScale (K s) ≤ 168*s := by
    linarith only [k,h.node_bound j.1 j.2.1 j.2.2.1 (r s)]
  have z := pow_le_pow_left₀ (show 0 ≤ layerScale (K s) from sqrt_nonneg _) i 2
  have w₀ := (lt_div_iff₀ j.1).mp (show w p < sectorMass (K s)/s from y)
  rw [layer_mass h.1.1] at w₀
  linarith only [z,w₀,mul_le_of_le_one_left (sq_nonneg (layerScale (K s))) kappa_le,
    mul_lt_mul_of_pos_right o.2 j.1]

theorem interior_contrast (hp : p ∈ innerSector) :
    ∃ K : ℝ → Body, (∀ᶠ s in 𝓝[>] (0:ℝ), InsertedAt (K s) p s) ∧
      Small (𝓝[>] 0) K ∧
      Tendsto (fun s => d (K s)/(2*s)) (𝓝[>] 0) (𝓝 (S*w p)) ∧
      Tendsto (fun s => excess (K s)/d (K s)) (𝓝[>] 0) (𝓝 leading) ∧
      ¬ Tendsto (fun s => gain (K s)) (𝓝[>] 0) (𝓝 beta) := by
  obtain ⟨K,e⟩ := inserted_family hp
  obtain ⟨h,l⟩ := inserted_distance hp e
  refine ⟨K,e,h,?_,?_,inserted_not_sharp hp e⟩
  · have a := l.div_const 2
    rw [show S*(2*w p)/2 = S*w p by ring] at a
    exact a.congr (fun s => by rw [div_div,mul_comm s])
  have b := (inserted_mass e).const_mul S
  have c := b.div l (mul_pos S_pos (mul_pos (by norm_num) (w_pos hp))).ne'
  rw [div_self (mul_pos S_pos (mul_pos (by norm_num) (w_pos hp))).ne'] at c
  have t := (matched_limits ((h.good.and h.pos).mono fun _ x =>
    ⟨x.1.1,x.1.2.1,x.2⟩) h.small).1.mul c
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [split_range,h.pos] with s u m
  simp only [Pi.div_apply]
  rw [← mul_div_assoc S,div_div_div_cancel_right₀ u.1.ne',← mul_div_assoc,
    div_mul_cancel₀ _ (mul_pos S_pos m).ne']

end Reuleaux
