import Formalization.ReuleauxStability.InradiusLimits
import Formalization.ReuleauxStability.GreenRecovery
import Formalization.ReuleauxStability.TailLimits

/-! Proposition 7.1 with the two strip families of the paper. Each
example specifies the actual three defect measures of the body. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {s x : ℝ}

lemma ends_body (s : ℝ) : ∃ K : Body, UnitWidth K ∧ Threefold K ∧
    (s ∈ halfSector → Realizes K (ends s) (ends s) (ends s)) := by
  by_cases h : s ∈ halfSector
  · have j : Join (ends s) (ends s) := by
      rw [Join,ends_integral (half_sector h) continuous_b,ends_integral (half_sector h) continuous_a]
      simp only [b_flip,a_flip,add_comm]
    have c := ends_cap h.2
    obtain ⟨K,r⟩ := green_realization c c c ⟨j,j,j⟩
    exact ⟨K,r.1,r.threefold,fun _ => r⟩
  exact ⟨triangle,triangle_width,threefold_of_period H_period,fun e => (h e).elim⟩

def symmetricEnds (s : ℝ) := (ends_body s).choose

lemma ends_data (h : s ∈ halfSector) :
    Realizes (symmetricEnds s) (ends s) (ends s) (ends s) := (ends_body s).choose_spec.2.2 h

lemma ends_peak (h : s ∈ halfSector) :
    v (ends s) (L/2) = 2*kappa*capHeight s ∧
    ∀ x ∈ sector, |v (ends s) x| ≤ v (ends s) (L/2) := by
  have a := half_sector h
  have i : v (ends s) (L/2) = 2*kappa*capHeight s := by
    rw [ends_value a,show L-L/2=L/2 by ring,box_after a h.2,a_half,← kappa]
    ring
  refine ⟨i,fun x hx => ?_⟩
  have u (t : ℝ) (ht : t ∈ sector) : v (box s) t ≤ Reuleaux.a t*capHeight s := by
    rcases le_total s t with l|l
    · exact (box_after a l).le
    rw [box_before' a ht l]
    exact sub_le_self _ (capHeight_nonneg _)
  rw [abs_of_nonneg (v_nonneg (ends_cap h.2) hx),i,ends_value a]
  have b := u _ (flip_mem hx)
  rw [a_flip] at b
  have c := mul_le_mul_of_nonneg_right (A_upper x) (capHeight_nonneg s)
  rw [A,show 1/S=2*kappa by rw [kappa]; ring] at c
  linarith only [u x hx,b,c]

lemma ends_exact (h : s ∈ halfSector) :
    sectorMass (symmetricEnds s) = 6*W (box s) ∧
    linearDist (symmetricEnds s) = 2*kappa*capHeight s ∧
    midpointMean (symmetricEnds s) = 2*kappa*capHeight s := by
  have c := ends_cap h.2
  have r := ends_data h
  obtain ⟨m,_,_,d⟩ := r.identities c c c
  obtain ⟨i,j,k⟩ := r.measures c c c
  rw [m,M,ends_weight (half_sector h),d,threefold_exact (ends_peak h).2,
    midpointMean,i,j,k,(ends_peak h).1]
  exact ⟨by ring,rfl,by ring⟩

lemma ends_limits :
    Tendsto (fun s => sectorMass (symmetricEnds s)/s^2) (𝓝[>] 0) (𝓝 (3*kappa)) ∧
    Tendsto (fun s => linearDist (symmetricEnds s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
  constructor
  · apply remainder_limit (C:=43)
    filter_upwards [split_range,Ioo_mem_nhdsGT (half_pos L_pos)] with s hs h
    obtain ⟨a,b⟩ := abs_le.mp (box_weight_expansion hs.2.1 hs.2.2)
    have p := hs.1
    have t := pow_le_pow_of_le_one p.le hs.2.2 (by decide : 3 ≤ 4)
    rw [(ends_exact (Ioo_subset_Icc_self h)).1,div_sub' (pow_ne_zero 2 p.ne'),abs_div,
      abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
    exact abs_le.mpr ⟨by linarith [pow_pos p 3],by linarith [pow_pos p 3]⟩
  apply remainder_limit (C:=2)
  filter_upwards [split_range,Ioo_mem_nhdsGT (half_pos L_pos)] with s hs h
  have p := hs.1
  rw [(ends_exact (Ioo_subset_Icc_self h)).2.1,div_sub' (pow_ne_zero 2 p.ne'),abs_div,
    abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2),
    show 2*kappa*capHeight s-s^2*kappa=2*kappa*(capHeight s-s^2/2) by ring,
    abs_mul,abs_of_pos (by linarith [kappa_pos] : 0 < 2*kappa)]
  apply (mul_le_mul (by linarith [kappa_le] : 2*kappa ≤ 2) (height_taylor p.le hs.2.2)
    (abs_nonneg _) (by norm_num)).trans
  linarith only [pow_le_pow_of_le_one p.le hs.2.2 (by decide : 3 ≤ 4)]

def SharpThreefold (K : ℝ → Body) (t : ℝ) :=
  (∀ s, UnitWidth (K s) ∧ Threefold (K s)) ∧
  (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d (K s)) ∧
  Tendsto (fun s => d (K s)) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun s => excess (K s)/d (K s)) (𝓝[>] 0) (𝓝 t)

theorem ends_sharp : SharpThreefold symmetricEnds 3 := by
  have p : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.pow 2,
      split_range.mono fun _ h => pow_pos h.1 2⟩
  have v : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ halfSector := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos L_pos)] with s h using Ioo_subset_Icc_self h
  obtain ⟨m,l⟩ := ends_limits
  have a := matched_family (K:=symmetricEnds) (v.mono fun _ h => ⟨(ends_data h).1,
    (ends_data h).2.1⟩) p (by linarith [kappa_pos] : 0 < 3*kappa) m
  have u := (a.first.2.mul (m.const_mul S)).add l
  rw [zero_mul,zero_add] at u
  have d₀ : Tendsto (fun s => d (symmetricEnds s)/s^2) (𝓝[>] 0) (𝓝 kappa) := by
    apply u.congr'
    filter_upwards [a.pos] with s t
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ (mul_pos S_pos t).ne',
      ← add_div,sub_add_cancel]
  have b := l.congr' (v.mono fun s h => congrArg (fun t => t/s^2)
    ((ends_exact h).2.1.trans (ends_exact h).2.2.symm))
  have y := (family_ratios a p m b d₀ kappa_pos).1
  rw [mul_div_cancel_right₀ _ kappa_pos.ne'] at y
  exact ⟨fun s => ⟨(ends_body s).choose_spec.1,(ends_body s).choose_spec.2.1⟩,
    a.good.mono fun _ t => t.2.2,a.d_zero,y⟩

theorem proposition_7_1 :
    (∀ K : ℕ → Body, (∀ i, UnitWidth (K i)) → (∀ i, Threefold (K i)) →
      (∀ i, 0 < d (K i)) → Tendsto (fun i => d (K i)) atTop (𝓝 0) →
        3/(1+S) ≤ liminf (fun i => excess (K i)/d (K i)) atTop) ∧
    (∀ K : Body, UnitWidth K → excess K ≤ 3*d K) ∧
    SharpThreefold centered (3/(1+S)) ∧ SharpThreefold symmetricEnds 3 :=
  ⟨threefold_liminf,fun _ => global_upper,threefold_sharp,ends_sharp⟩

theorem threefold_measures (h : s ∈ halfSector) :
    (μ₀ (centered s) = band (L/2) s ∧ μ₁ (centered s) = band (L/2) s ∧
      μ₂ (centered s) = band (L/2) s) ∧
    (μ₀ (symmetricEnds s) = ends s ∧ μ₁ (symmetricEnds s) = ends s ∧
      μ₂ (symmetricEnds s) = ends s) := by
  have a := band_cap h.2
  have b := ends_cap h.2
  exact ⟨((band_exists s).choose_spec.2.2 h).measures a a a,(ends_data h).measures b b b⟩

end Reuleaux
