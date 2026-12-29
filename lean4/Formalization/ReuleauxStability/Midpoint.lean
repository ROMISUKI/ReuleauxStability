import Formalization.ReuleauxStability.Realization
import Formalization.ReuleauxStability.FixedFit

/-! The midpoint insertion from §7 and its two asymptotic scales. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

variable {K : Body} {μ : Measure ℝ}

lemma Realizes.threefold (h : Realizes K μ μ μ) : Threefold K := by
  obtain ⟨h,_,a,b,c⟩ := h
  have u : ∀ x ∈ sector, angular K (L+x) = 1-angular K x ∧
      angular K (2*L+x) = angular K x := by
    intro x hx
    have e := (b hx).symm.trans (a hx)
    have f := (c hx).symm.trans (a hx)
    rw [f₁,f₀,add_comm L x,H_shift] at e
    rw [f₂,f₀,add_comm (2*L) x,H_period x] at f
    rw [add_comm L x,add_comm (2*L) x]
    exact ⟨by linarith,by linarith⟩
  apply threefold_of_period
  let P := fun x => angular K (x+2*L) = angular K x
  have p : Function.Periodic P π := by
    intro x
    unfold P
    rw [add_right_comm x π,h.angular_pi,h.angular_pi]
    simp
  apply three_sectors p
  · intro x hx
    unfold P
    rw [add_comm]; exact (u x hx).2
  · intro x hx
    unfold P
    rw [show L+x+2*L=x+π by unfold L; ring,h.angular_pi,(u x hx).1]
  · intro x hx
    unfold P
    rw [show 2*L+x+2*L=L+x+π by unfold L; ring,h.angular_pi,(u x hx).1,(u x hx).2]
    ring

lemma short_integral {f : ℝ → ℝ} (c : Continuous f) :
    Tendsto (fun s => (∫ t in (0:ℝ)..s, f t)/s) (𝓝[>] 0) (𝓝 (f 0)) := by
  have e := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 0)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  simpa only [zero_add,intervalIntegral.integral_same,sub_zero,smul_eq_mul,
    div_eq_inv_mul] using e.tendsto_slope_zero_right

def band (x s : ℝ) : Measure ℝ := volume.restrict (Ioc (x-s) (x+s))

lemma band_limit {f : ℝ → ℝ} (c : Continuous f) (x : ℝ) :
    Tendsto (fun s => (∫ t, f t ∂band x s)/s) (𝓝[>] 0) (𝓝 (2*f x)) := by
  have a := short_integral (show Continuous (fun t => f (x-t)) by fun_prop)
  have b := short_integral (show Continuous (fun t => f (t+x)) by fun_prop)
  rw [two_mul]
  simp only [sub_zero,zero_add] at a b
  apply (a.add b).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have p : 0 < s := hs
  rw [← add_div,intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_right,
    sub_zero,zero_add,add_comm s x,intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by linarith : x-s ≤ x+s)]
  rfl

lemma band_cap {s : ℝ} (hs : s ≤ L/2) : band (L/2) s ≤ box L :=
  Measure.restrict_mono (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl

lemma band_join {s : ℝ} (hs : 0 ≤ s) : Join (band (L/2) s) (band (L/2) s) := by
  have e : L/2-s ≤ L/2+s := by linarith
  rw [Join,band,← intervalIntegral.integral_of_le e,← intervalIntegral.integral_of_le e]
  simp_rw [show a = fun x => b (L-x) from rfl]
  rw [intervalIntegral.integral_comp_sub_left,show L-(L/2+s)=L/2-s by ring,
    show L-(L/2-s)=L/2+s by ring]

lemma band_exists (s : ℝ) : ∃ K : Body, UnitWidth K ∧ Threefold K ∧
    (s ∈ Icc 0 (L/2) → Realizes K (band (L/2) s) (band (L/2) s) (band (L/2) s)) := by
  by_cases hs : s ∈ Icc (0:ℝ) (L/2)
  · have a := band_cap hs.2
    have b := band_join hs.1
    obtain ⟨K,h⟩ := green_realization a a a ⟨b,b,b⟩
    exact ⟨K,h.1,h.threefold,fun _ => h⟩
  · exact ⟨triangle,triangle_width,threefold_of_period H_period,fun h => (hs h).elim⟩

def centered (s : ℝ) := (band_exists s).choose
lemma centered_sym (s : ℝ) : UnitWidth (centered s) ∧ Threefold (centered s) :=
  ⟨(band_exists s).choose_spec.1,(band_exists s).choose_spec.2.1⟩

def midMass (s : ℝ) := W (band (L/2) s)
def midValue (s : ℝ) := v (band (L/2) s) (L/2)

lemma center_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    midValue s-C*((1+S)*midMass s)^2 ≤ d (centered s) ∧
    d (centered s) ≤ (1+S)*midMass s ∧ excess (centered s) ≤ 3*midMass s := by
  obtain ⟨C,p,b⟩ := fixed_fit
  refine ⟨C,p,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos L_pos)] with s hs
  have r := (band_exists s).choose_spec.2.2 (Ioo_subset_Icc_self hs)
  change Realizes (centered s) _ _ _ at r
  have h := band_cap hs.2.le
  have m : sectorMass (centered s) = 3*midMass s := by
    rw [(r.identities h h h).1,M,midMass]; ring
  have u : dist (centered s) triangle ≤ (1+S)*midMass s := by
    have z := threefold_dist r.1 r.2.1 r.threefold
    rw [m] at z
    linarith
  have q := (b (centered s)).midpoint
  rw [← r.2.2.1 half_mem,← r.2.2.2.1 half_mem,← r.2.2.2.2 half_mem] at q
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg u 2) p.le
  refine ⟨?_,(d_le_dist _).trans u,?_⟩
  · unfold midValue
    linarith
  · obtain ⟨_,e,l,_⟩ := matched_slope r.1 r.2.1
    linarith

theorem center_distance :
    Tendsto (fun s => d (centered s)/s) (𝓝[>] 0) (𝓝 ((1+S)*(2*w (L/2)))) := by
  obtain ⟨C,_,b⟩ := center_bounds
  have m : Tendsto (fun s => midMass s/s) (𝓝[>] 0) (𝓝 (2*w (L/2))) :=
    band_limit continuous_w _
  have v : Tendsto (fun s => midValue s/s) (𝓝[>] 0) (𝓝 ((1+S)*(2*w (L/2)))) := by
    have e : (1+S)*(2*w (L/2)) = 2*G (L/2) (L/2) := by
      rw [G_diag,A_half]
      have := S_pos
      field_simp
      ring
    rw [e]
    exact band_limit (show Continuous (G (L/2)) by unfold G; fun_prop) _
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have u := (tendsto_const_nhds (x:=1+S)).mul m
  have l := v.sub ((tendsto_const_nhds (x:=C)).mul ((u.pow 2).mul t))
  simp only [mul_zero,sub_zero] at l
  apply l.squeeze' u
  · filter_upwards [b,self_mem_nhdsWithin] with s hs hp
    have p : 0 < s := hp
    have e := (div_le_div_of_nonneg_right hs.1 p.le)
    refine le_trans (le_of_eq ?_) e
    field_simp
  · filter_upwards [b,self_mem_nhdsWithin] with s hs hp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs.2.1 (show 0 < s from hp).le

theorem threefold_sharp :
    (∀ s, UnitWidth (centered s) ∧ Threefold (centered s)) ∧
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d (centered s)) ∧
    Tendsto (fun s => d (centered s)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => excess (centered s)/d (centered s)) (𝓝[>] 0) (𝓝 (3/(1+S))) := by
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p := w_pos (show L/2 ∈ innerSector from ⟨half_pos L_pos,by linarith [L_pos]⟩)
  have r := S_pos
  have a : 0 < (1+S)*(2*w (L/2)) := by positivity
  have dp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d (centered s) := by
    filter_upwards [center_distance.eventually (Ioi_mem_nhds a),self_mem_nhdsWithin] with s e hs
    exact (zero_mul s).symm.trans_lt ((lt_div_iff₀ (show 0 < s from hs)).mp e)
  have d0 : Tendsto (fun s => d (centered s)) (𝓝[>] 0) (𝓝 0) := by
    have q := center_distance.mul t
    rw [mul_zero] at q
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs using div_mul_cancel₀ _ (show 0<s from hs).ne'
  refine ⟨centered_sym,dp,d0,?_⟩
  have m : Tendsto (fun s => midMass s/s) (𝓝[>] 0) (𝓝 (2*w (L/2))) :=
    band_limit continuous_w _
  have u := ((tendsto_const_nhds (x:=(3:ℝ))).mul m).div center_distance a.ne'
  rw [show 3*(2*w (L/2))/((1+S)*(2*w (L/2)))=3/(1+S) by field_simp] at u
  have l := (tendsto_const_nhds (x:=symSlope)).sub
    ((tendsto_const_nhds (x:=28*√(245*π)^3)).mul d0.sqrt)
  simp only [sqrt_zero,mul_zero,sub_zero,symSlope] at l
  apply l.squeeze' u
  · filter_upwards [dp,d0.eventually (Iio_mem_nhds (show 0<L/48 by linarith [L_pos]))]
      with s hs e
    exact threefold_lower (centered_sym s).1 (centered_sym s).2 hs (le_of_lt e)
  · obtain ⟨_,_,b⟩ := center_bounds
    filter_upwards [b,dp,self_mem_nhdsWithin] with s hs e hp
    simp only [Pi.div_apply]
    rw [← mul_div_assoc,div_div_div_cancel_right₀ (show 0 < s from hp).ne']
    exact div_le_div_of_nonneg_right hs.2.2 e.le

end Reuleaux
