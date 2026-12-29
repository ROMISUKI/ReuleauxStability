import Formalization.ReuleauxStability.Cubic
import Formalization.ReuleauxStability.SplitPath

/-! The sharp-family side of Theorem 1.1, including exact distance levels. -/
noncomputable section
namespace Reuleaux
open Set Real Filter
open scoped Topology

def gain (K : Body) := (leading*d K - excess K)/√(d K)^3

lemma right_zero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma split_range : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s ∈ sector ∧ s ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT L_pos,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs ht
  exact ⟨hs.1,Ioo_subset_Icc_self hs,ht.2.le⟩

lemma remainder_limit {F : ℝ → ℝ} {m C : ℝ}
    (b : ∀ᶠ s in 𝓝[>] (0:ℝ), |F s - m| ≤ C*s) : Tendsto F (𝓝[>] 0) (𝓝 m) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := (tendsto_const_nhds (x:=C)).mul right_zero
  rw [mul_zero] at t
  exact tendsto_const_nhds.squeeze' t (Eventually.of_forall fun _ => dist_nonneg)
    (b.mono fun _ h => by rw [Real.dist_eq]; exact h)

theorem split_distance_limit :
    Tendsto (fun s => d (splitBody s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  obtain ⟨C,p,b⟩ := split_distance_expansion
  apply remainder_limit (C:=C+1)
  filter_upwards [split_range] with s hs
  obtain ⟨q,h,l⟩ := hs
  rw [div_sub' (pow_ne_zero 2 q.ne'),abs_div,abs_of_pos (by positivity : 0<s^2),
    div_le_iff₀ (by positivity)]
  obtain ⟨i,j⟩ := abs_le.mp (b _ h l)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q.le l (by decide : 3 ≤ 4)) p.le
  have u := mul_le_mul_of_nonneg_right kappa_le (show 0 ≤ s^3 by positivity)
  have v := mul_nonneg kappa_pos.le (show 0 ≤ s^3 by positivity)
  exact abs_le.mpr ⟨by linarith only [i,k,u],by linarith [show 0 ≤ s^3 by positivity]⟩

theorem split_deficit_limit :
    Tendsto (fun s => (leading*d (splitBody s) - excess (splitBody s))/s^3)
      (𝓝[>] 0) (𝓝 gamma) := by
  obtain ⟨C,_,b⟩ := split_deficit_expansion
  apply remainder_limit (C:=C)
  filter_upwards [split_range] with s hs
  obtain ⟨q,h,l⟩ := hs
  rw [div_sub' (pow_ne_zero 3 q.ne'),abs_div,abs_of_pos (by positivity : 0<s^3),
    div_le_iff₀ (by positivity)]
  rw [mul_comm (s^3) gamma,show C*s*s^3=C*s^4 by ring]
  exact b _ h l

lemma split_positive : ∀ᶠ s in 𝓝[>] (0:ℝ), s^2/4 < d (splitBody s) := by
  filter_upwards [split_range,split_distance_limit.eventually
    (Ioi_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))] with s hs he
  have p := hs.1
  have e := (lt_div_iff₀ (pow_pos p 2)).mp (show 1/4 < d (splitBody s)/s^2 from he)
  linarith

theorem split_gain :
    Tendsto (fun s => gain (splitBody s)) (𝓝[>] 0) (𝓝 beta) := by
  have e : gamma / (√(1/2))^3 = beta := by
    rw [sqrt_div (by norm_num),sqrt_one,beta]
    have p : 0 < √2 := by positivity
    field_simp
  rw [← e]
  apply (split_deficit_limit.div (split_distance_limit.sqrt.pow 3) (by positivity)).congr'
  filter_upwards [split_range] with s hs
  have p := hs.1
  simp only [Pi.div_apply,sqrt_div (d_nonneg _),sqrt_sq p.le,div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 3 p.ne'),gain]

lemma split_level_exists :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s ∈ Ioc (0:ℝ) (2*√t), d (splitBody s) = t := by
  have u : Tendsto (fun t => 2*√t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul right_zero.sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by norm_num : (0:ℝ) < 2) (sqrt_pos.mpr (show 0<t from ht))
  filter_upwards [u.eventually split_positive,u.eventually split_range,self_mem_nhdsWithin]
    with t b h ht
  have p : 0 < t := ht
  rw [mul_pow,sq_sqrt p.le] at b
  obtain ⟨s,hs,e⟩ := split_levels h.2.1 (t:=t) ⟨p.le,by linarith⟩
  have z : s ≠ 0 := by rintro rfl; rw [split_zero] at e; exact p.ne e
  exact ⟨s,⟨lt_of_le_of_ne hs.1 z.symm,hs.2⟩,e⟩

open Classical in
def splitParameter (t : ℝ) :=
  if h : ∃ s ∈ Ioc 0 (2*√t), d (splitBody s) = t then h.choose else 0

def competitor (t : ℝ) := splitBody (splitParameter t)

lemma parameter_spec :
    ∀ᶠ t in 𝓝[>] (0:ℝ), splitParameter t ∈ Ioc 0 (2*√t) ∧ d (competitor t) = t := by
  filter_upwards [split_level_exists] with t h
  unfold competitor splitParameter
  rw [dite_eq_left h]
  exact h.choose_spec

lemma parameter_limit : Tendsto splitParameter (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,parameter_spec.mono fun _ h => h.1.1⟩
  have e : Tendsto (fun t => 2*√t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul right_zero.sqrt
  exact tendsto_const_nhds.squeeze' e (parameter_spec.mono fun _ h => h.1.1.le)
    (parameter_spec.mono fun _ h => h.1.2)

theorem sharp_competitor :
    (∀ t, UnitWidth (competitor t)) ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), d (competitor t) = t) ∧
    Tendsto (fun t => (leading*t-excess (competitor t))/√t^3) (𝓝[>] 0) (𝓝 beta) := by
  refine ⟨fun _ => split_width _,parameter_spec.mono fun _ h => h.2,?_⟩
  apply (split_gain.comp parameter_limit).congr'
  filter_upwards [parameter_spec] with t h
  change gain (competitor t) = _
  rw [gain,h.2]

theorem sharp_side (b : ℝ) (hb : b < beta) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), minArea t ≤ excess (competitor t) ∧
      excess (competitor t) < leading*t-b*√t^3 := by
  obtain ⟨w,e,l⟩ := sharp_competitor
  filter_upwards [e,l.eventually (Ioi_mem_nhds hb),self_mem_nhdsWithin] with t he h ht
  have p : 0 < t := ht
  obtain ⟨K,_,v,m⟩ := level_minimum (t:=t) ⟨_,w t,he⟩
  have u := (lt_div_iff₀ (pow_pos (sqrt_pos.mpr p) 3)).mp
    (show b < (leading*t-excess (competitor t))/√t^3 from h)
  exact ⟨v.symm.trans_le (m _ ⟨w t,he⟩),by linarith⟩

end Reuleaux
