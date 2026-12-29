import Formalization.ReuleauxStability.Inradius
import Formalization.ReuleauxStability.SplitMoments

/-! Inradius excess for the split switch and for an interval inserted
at the midpoint of just one sector (§7). The two distance scales differ. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

variable {K : ℝ → Body} {u : ℝ → ℝ} {m r t : ℝ}

lemma matched_family (a : ∀ᶠ s in 𝓝[>] (0:ℝ), UnitWidth (K s) ∧ Nodes (K s))
    (p : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (l : 0 < m)
    (b : Tendsto (fun s => sectorMass (K s)/u s) (𝓝[>] 0) (𝓝 m)) :
    Small (𝓝[>] 0) K := by
  have e : Tendsto (fun s => sectorMass (K s)) (𝓝[>] 0) (𝓝 0) := by
    have i := b.mul (tendsto_nhds_of_tendsto_nhdsWithin p)
    rw [mul_zero] at i
    exact i.congr' ((p.eventually self_mem_nhdsWithin).mono fun s h =>
      div_mul_cancel₀ _ (show 0 < u s from h).ne')
  refine ⟨?_,e⟩
  filter_upwards [a,p.eventually self_mem_nhdsWithin,b.eventually (Ioi_mem_nhds l),
    e.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < (1/28)^2))] with s w i j k
  have v := (lt_div_iff₀ (show 0 < u s from i)).mp (show 0 < sectorMass (K s)/u s from j)
  rw [zero_mul] at v
  exact ⟨w.1,w.2,positive_small w.1 w.2 v k⟩

lemma family_ratios (a : Small (𝓝[>] 0) K) (p : Tendsto u (𝓝[>] 0) (𝓝[>] 0))
    (b : Tendsto (fun s => sectorMass (K s)/u s) (𝓝[>] 0) (𝓝 m))
    (c : Tendsto (fun s => midpointMean (K s)/u s) (𝓝[>] 0) (𝓝 r))
    (e : Tendsto (fun s => d (K s)/u s) (𝓝[>] 0) (𝓝 t)) (l : 0 < t) :
    Tendsto (fun s => excess (K s)/d (K s)) (𝓝[>] 0) (𝓝 (m/t)) ∧
    Tendsto (fun s => (inradius (K s)-inradius triangle)/d (K s)) (𝓝[>] 0) (𝓝 (r/t)) := by
  have i := (matched_limits ((a.good.and a.pos).mono fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩) a.small).1
  have j := i.mul (b.const_mul S)
  rw [← mul_assoc,leading_mul,one_mul] at j
  have q : Tendsto (fun s => excess (K s)/u s) (𝓝[>] 0) (𝓝 m) := by
    apply j.congr'
    filter_upwards [a.pos] with s h
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ (mul_pos S_pos h).ne']
  have d₀ : Tendsto (fun s => (inradius (K s)-inradius triangle)/u s) (𝓝[>] 0) (𝓝 r) := by
    have h := (a.small.mul b).const_mul 1024
    rw [zero_mul,mul_zero] at h
    have lo := c.sub h
    rw [sub_zero] at lo
    apply lo.squeeze' c
    · filter_upwards [a.good,p.eventually self_mem_nhdsWithin] with s w y
      rw [← mul_div_assoc,← mul_div_assoc,← sub_div]
      exact div_le_div_of_nonneg_right (by
        rw [triangle_inradius]
        linarith only [(inradius_bounds w.1 w.2.1).1]) (show 0 < u s from y).le
    filter_upwards [a.good,p.eventually self_mem_nhdsWithin] with s w y
    exact div_le_div_of_nonneg_right (by
      rw [triangle_inradius]
      linarith only [(inradius_bounds w.1 w.2.1).2]) (show 0 < u s from y).le
  exact ⟨(q.div e l.ne').congr' ((p.eventually self_mem_nhdsWithin).mono fun s h =>
      div_div_div_cancel_right₀ (show 0 < u s from h).ne' _ _),
    (d₀.div e l.ne').congr' ((p.eventually self_mem_nhdsWithin).mono fun s h =>
      div_div_div_cancel_right₀ (show 0 < u s from h).ne' _ _)⟩

lemma split_midpoint :
    Tendsto (fun s => midpointMean (splitBody s)/s^2) (𝓝[>] 0) (𝓝 (kappa/3)) := by
  apply remainder_limit (C:=2)
  filter_upwards [split_range,Ioo_mem_nhdsGT (half_pos L_pos)] with s hs h
  obtain ⟨p,q,l⟩ := hs
  obtain ⟨a,n,i,j,k⟩ := split_data q
  obtain ⟨_,_,_,_,i',j',k'⟩ := green_representation a n
  rw [midpointMean,i' half_mem,j' half_mem,k' half_mem,← i half_mem,← j half_mem,← k half_mem,
    right_value p.le,show L-L/2=L/2 by ring,box_after q h.2.le,a_half,← kappa,
    div_sub' (pow_ne_zero 2 p.ne'),abs_div,abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
  have f := small_v (ends_cap (compensation q).1.2) (far_weight q) half_mem
  have g := mul_le_mul_of_nonneg_left (abs_le.mp (height_taylor p.le l)).1 kappa_pos.le
  have y := mul_le_mul_of_nonneg_left (capHeight_bounds q).2 kappa_pos.le
  have z := mul_le_of_le_one_left (show 0 ≤ s^4 by positivity) kappa_le
  have t := pow_le_pow_of_le_one p.le l (by decide : 3 ≤ 4)
  exact abs_le.mpr ⟨by linarith [f.1,pow_pos p 3],by linarith [f.2,pow_pos p 3]⟩

theorem split_inradius :
    Tendsto (fun s => excess (splitBody s)/d (splitBody s)) (𝓝[>] 0) (𝓝 leading) ∧
    Tendsto (fun s => (inradius (splitBody s)-inradius triangle)/d (splitBody s))
      (𝓝[>] 0) (𝓝 (1/(3*S))) := by
  have p : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.pow 2,
      split_range.mono fun _ h => pow_pos h.1 2⟩
  have a := matched_family (K:=splitBody)
    (split_range.mono fun _ h => ⟨split_width _,(split_data h.2.1).2.1⟩) p kappa_pos split_mass_limit
  have y := family_ratios a p split_mass_limit split_midpoint split_distance_limit (by norm_num)
  rwa [show kappa/(1/2) = leading by rw [leading_eq]; ring,
    show kappa/3/(1/2) = 1/(3*S) by rw [kappa]; ring] at y

end Reuleaux
