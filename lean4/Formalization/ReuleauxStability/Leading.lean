import Formalization.ReuleauxStability.SharpFamily

/-! First-order asymptotics for all three optimization problems of §1,
and the sharp-family inequalities at second order. -/
noncomputable section
namespace Reuleaux
open Filter Set Real
open scoped Topology

def ratioRange (ρ : ℝ) :=
  {r : ℝ | ∃ K : Body, UnitWidth K ∧ 0 < d K ∧ d K ≤ ρ ∧ excess K/d K = r}
def minRatio (ρ : ℝ) := sInf (ratioRange ρ)

lemma ratio_bdd (ρ : ℝ) : BddBelow (ratioRange ρ) := by
  refine ⟨0,?_⟩
  rintro _ ⟨K,h,p,_,rfl⟩
  exact div_nonneg (blaschke_lebesgue h).1 p.le

lemma ratio_level_bound {K : Body} (h : UnitWidth K) (p : 0 < d K) :
    minRatio (d K) ≤ excess K/d K :=
  csInf_le (ratio_bdd _) ⟨K,h,p,le_rfl,rfl⟩

lemma area_ratio_order : ∀ᶠ t in 𝓝[>] (0:ℝ),
    (ratioRange t).Nonempty ∧ minRatio t ≤ minArea t/t := by
  obtain ⟨δ,hδ,l⟩ := small_levels
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  obtain ⟨K,h,e,r,_⟩ := l t (Ioo_subset_Icc_self ht)
  have m : minArea t/t ∈ ratioRange t :=
    ⟨K,h,ht.1.trans_eq e.symm,e.le,by rw [e,r]⟩
  exact ⟨⟨_,m⟩,csInf_le (ratio_bdd t) m⟩

theorem sharp_ratio_side (b : ℝ) (hb : b < beta) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), minRatio t ≤ minArea t/t ∧ minArea t/t < leading - b*√t := by
  filter_upwards [area_ratio_order,sharp_side b hb,self_mem_nhdsWithin] with t h k p
  have pt : 0 < t := p
  have u := k.1.trans_lt k.2
  rw [pow_succ _ 2,sq_sqrt pt.le] at u
  exact ⟨h.2,(div_lt_iff₀ pt).mpr (by linarith)⟩

theorem ratio_sandwich : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    leading - C*√t ≤ minRatio t ∧ minRatio t ≤ minArea t/t ∧ minArea t/t < leading := by
  obtain ⟨C,p,b⟩ := ratio_lower
  refine ⟨C,p,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < L/48 by linarith [L_pos]),
    sharp_ratio_side 0 beta_pos,area_ratio_order] with t ht k r
  refine ⟨le_csInf r.1 ?_,k.1,by simpa using k.2⟩
  rintro _ ⟨K,h,u,l,rfl⟩
  apply le_trans _ (b _ h u (l.trans ht.2.le))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) p.le) _

theorem leading_asymptotics :
    Tendsto (fun t => minArea t/t) (𝓝[>] 0) (𝓝 (2/√3)) ∧
    Tendsto minRatio (𝓝[>] 0) (𝓝 (2/√3)) := by
  obtain ⟨C,_,b⟩ := ratio_sandwich
  have l : Tendsto (fun t => leading - C*√t) (𝓝[>] 0) (𝓝 leading) := by
    simpa using (tendsto_const_nhds (x:=leading)).sub ((tendsto_const_nhds (x:=C)).mul right_zero.sqrt)
  exact ⟨l.squeeze' tendsto_const_nhds (b.mono fun _ h => h.1.trans h.2.1)
      (b.mono fun _ h => h.2.2.le),l.squeeze' tendsto_const_nhds (b.mono fun _ h => h.1)
      (b.mono fun _ h => h.2.1.trans h.2.2.le)⟩

lemma scaled_right {a : ℝ} (p : 0 < a) :
    Tendsto (fun t => t/a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.div_const a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht p

lemma inverse_lower : ∀ᶠ z in 𝓝[>] (0:ℝ), z/leading ≤ maxDist z := by
  obtain ⟨δ,hδ,l⟩ := small_levels
  have t := scaled_right leading_pos
  filter_upwards [t.eventually (Ioo_mem_nhdsGT hδ),t.eventually (sharp_ratio_side 0 beta_pos),
    self_mem_nhdsWithin] with z hz u h
  obtain ⟨K,w,e,r,_⟩ := l _ (Ioo_subset_Icc_self hz)
  have b := (div_lt_iff₀ hz.1).mp u.2
  rw [zero_mul,sub_zero,mul_div_cancel₀ _ leading_pos.ne'] at b
  obtain ⟨T,_,m,v⟩ := budget_maximum (show 0 < z from h).le
  exact e.symm.trans_le ((v _ ⟨w,r.trans_le b.le⟩).trans_eq m)

theorem leading_inverse : Tendsto (fun z => maxDist z/z) (𝓝[>] 0) (𝓝 (1/leading)) := by
  have p : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < maxDist z := by
    filter_upwards [inverse_lower,self_mem_nhdsWithin] with z h hz
    exact (div_pos (show 0<z from hz) leading_pos).trans_le h
  have t := tendsto_nhdsWithin_iff.mpr
    (show Tendsto maxDist (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ z in 𝓝[>] (0:ℝ), maxDist z ∈ Ioi 0
      from ⟨inverse_tends_zero,p⟩)
  have l : Tendsto (fun z => minRatio (maxDist z)) (𝓝[>] 0) (𝓝 leading) :=
    leading_asymptotics.2.comp t
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div l leading_pos.ne'
  apply tendsto_const_nhds.squeeze' u
  · filter_upwards [inverse_lower,self_mem_nhdsWithin] with z b hz
    rw [le_div_iff₀ (show 0 < z from hz),div_mul_eq_mul_div,one_mul]
    exact b
  · filter_upwards [p,l.eventually (Ioi_mem_nhds leading_pos),self_mem_nhdsWithin] with z m b hz
    have a : 0 < z := hz
    obtain ⟨K,⟨w,e⟩,r,_⟩ := budget_maximum a.le
    change maxDist z/z ≤ 1/minRatio (maxDist z)
    have v := ratio_level_bound w (m.trans_eq r.symm)
    rw [r] at v
    rw [div_le_div_iff₀ a (show 0 < minRatio (maxDist z) from b),one_mul,mul_comm]
    exact ((le_div_iff₀ m).mp v).trans e

end Reuleaux
