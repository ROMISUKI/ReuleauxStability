import Formalization.ReuleauxStability.Symmetry

/-! Local sharpness of the global upper coefficient in Proposition 7.1.
Use the Minkowski mean of two oppositely rotated triangles, which gives
half-density strips at both ends of all three sectors. -/
noncomputable section
namespace Reuleaux
open Real Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

def averaged (s : ℝ) := interpolate (rotateBody triangle s) (rotateBody triangle (-s)) (1/2)
def amp (s : ℝ) := (1-cos s)/√3

lemma averaged_width (s : ℝ) : UnitWidth (averaged s) :=
  interpolate_width (triangle_width.rotate _) (triangle_width.rotate _) (by constructor <;> norm_num)

lemma averaged_support (s x : ℝ) :
    angular (averaged s) x = (H (x+s) + H (x-s))/2 := by
  rw [angular,averaged,interpolate_support _ _ (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)]
  change (1-1/2)*angular (rotateBody triangle s) x +
    1/2*angular (rotateBody triangle (-s)) x = _
  rw [angular_rotate,angular_rotate,sub_eq_add_neg x s]
  unfold H
  ring

lemma averaged_period (s : ℝ) : Function.Periodic (angular (averaged s)) (2*L) := by
  intro x
  rw [averaged_support,averaged_support,add_right_comm x (2*L) s,
    add_sub_right_comm,H_period _,H_period _]

lemma H_reflect {s : ℝ} (hs : s ∈ sector) : H (-s) = 1-H s := by
  have e := H_shift (-s)
  rw [neg_add_eq_sub,H_weight (flip_mem hs),A_flip] at e
  rw [H_weight hs]
  linarith

lemma averaged_nodes {s : ℝ} (hs : s ∈ sector) : Nodes (averaged s) := by
  have a : angular (averaged s) 0 = 1/2 := by
    rw [averaged_support,zero_add,zero_sub,H_reflect hs]; ring
  have p := averaged_period s
  have v := (averaged_width s).angular_pi 0
  rw [zero_add,show π=L+2*L by unfold L; ring,p L,a] at v
  exact ⟨a,by linarith,by simpa only [zero_add,a] using p 0⟩

lemma H_disk (x : ℝ) : H x ≤ 1-cos (x-L/2)/√3 := by
  have e : harmonic vertex x = -cos (x-L/2)/√3 := by
    rw [harmonic,vertex,real_inner_smul_right,normal_dot,← cos_neg (L/2-x),neg_sub]; ring
  apply supp_le
  intro y hy
  have a : ⟪normal x,y⟫ ≤ harmonic vertex x + 1 := disk_support (normal_norm _) hy.1.1
  rw [e,neg_div] at a
  linarith

lemma wave_identity (s x : ℝ) :
    (1-cos (x+s-L/2)/√3+(1-cos (x-s-L/2)/√3))/2-(1-cos (x-L/2)/√3) =
      amp s * cos (x-L/2) := by
  rw [show x+s-L/2=x-L/2+s by ring,show x-s-L/2=x-L/2-s by ring,cos_add,cos_sub (x-L/2),amp]
  ring

lemma avg_bound {s : ℝ} (hs : s ∈ sector) : dist (averaged s) triangle ≤ amp s := by
  have p : 0 ≤ amp s := div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
  have h := averaged_width s
  have n := averaged_nodes hs
  obtain ⟨a,_,_,_,e,_⟩ := green_representation h n
  obtain ⟨i,j⟩ := threefold_equal h n (threefold_of_period (averaged_period s))
  have b : ∀ x ∈ sector, |f₀ (averaged s) x| ≤ amp s := by
    intro x hx
    rw [abs_of_nonneg ((v_nonneg a hx).trans_eq (e hx)),f₀,averaged_support,(H_sector hx).1]
    have le := mul_le_of_le_one_right p (cos_le_one (x-L/2))
    rw [← wave_identity] at le
    linarith [H_disk (x+s),H_disk (x-s)]
  apply three_dist h triangle_width p b
  · intro x hx
    have q := b x hx
    rwa [← i,f₁,abs_neg] at q
  · intro x hx
    have q := b x hx
    rwa [← j,f₂] at q

lemma equal_mass {K : Body} (h : UnitWidth K) (n : Nodes K) (k : Threefold K) :
    sectorMass K = 3*(∫ x in (0:ℝ)..L, f₀ K x) := by
  obtain ⟨a,b,c,_,e,f,g⟩ := green_representation h n
  obtain ⟨i,j⟩ := threefold_equal h n k
  rw [i] at f
  rw [j] at g
  have v : ∀ μ, μ ≤ box L → EqOn (v μ) (f₀ K) sector → W μ = ∫ x in (0:ℝ)..L, f₀ K x := by
    intro μ l z
    rw [← integral_v l]
    exact intervalIntegral.integral_congr (by rw [uIcc_of_le L_pos.le]; exact z)
  rw [sectorMass,M,v _ a e,v _ b f,v _ c g]
  ring

lemma avg_mass {s : ℝ} (p : 0 ≤ s) (b : s ≤ L/2) :
    3 * (2*sin (L/2-s)) * amp s ≤ sectorMass (averaged s) := by
  have hs : s ∈ sector := ⟨p,by linarith⟩
  have n := averaged_nodes hs
  have h := averaged_width s
  obtain ⟨a,_,_,_,e,_⟩ := green_representation h n
  let f := f₀ (averaged s)
  have nn : ∀ x ∈ sector, 0 ≤ f x :=
    fun x hx => (v_nonneg a hx).trans_eq (e hx)
  have co : Continuous f := (continuous_angular _).sub (continuous_angular _)
  have i := co.intervalIntegrable (μ:=volume)
  have sl : s ≤ L-s := by linarith
  have ll : L-s ≤ L := by linarith
  have eq : EqOn f (fun x => amp s * cos (x-L/2)) (uIcc s (L-s)) := by
    rw [uIcc_of_le sl]
    intro x hx
    have hx' : x ∈ sector := ⟨p.trans hx.1,hx.2.trans ll⟩
    unfold f f₀
    rw [averaged_support,(H_sector hx').1,
      (H_sector (show x+s ∈ sector from ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1,
      (H_sector (show x-s ∈ sector from ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1]
    exact wave_identity _ _
  have l : 0 ≤ ∫ x in (0:ℝ)..s, f x :=
    intervalIntegral.integral_nonneg p fun _ hx => nn _ ⟨hx.1,hx.2.trans hs.2⟩
  have r : 0 ≤ ∫ x in L-s..L, f x :=
    intervalIntegral.integral_nonneg ll fun _ hx => nn _ ⟨(p.trans sl).trans hx.1,hx.2⟩
  rw [equal_mass h n (threefold_of_period (averaged_period s)),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s L),
    ← intervalIntegral.integral_add_adjacent_intervals (i s (L-s)) (i (L-s) L),
    intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right cos,integral_cos,
    show L-s-L/2=L/2-s by ring,show s-L/2=-(L/2-s) by ring,sin_neg]
  linarith

def trialSlope (s : ℝ) := 3*(2*sin (L/2-s))-28*π*√(π*amp s)

lemma avg_area_lower {s : ℝ} (p : 0 ≤ s) (b : s ≤ L/2) :
    trialSlope s * amp s ≤ excess (averaged s) := by
  have hs : s ∈ sector := ⟨p,by linarith⟩
  have n := averaged_nodes hs
  have h := averaged_width s
  obtain ⟨_,e,_,q⟩ := matched_slope h n
  have u : sectorMass (averaged s) ≤ π * amp s := (actual_mass_bound h n).trans
    (mul_le_mul_of_nonneg_left (avg_bound hs) pi_pos.le)
  have r : loss (averaged s) ≤ 28*√(π*amp s)^3 := q.trans (by gcongr)
  rw [pow_succ _ 2,sq_sqrt ((sectorMass_nonneg h).trans u)] at r
  unfold trialSlope
  linarith [avg_mass p b]

theorem upper_sharp :
    (∀ s, UnitWidth (averaged s) ∧ Threefold (averaged s)) ∧
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d (averaged s)) ∧
    Tendsto (fun s => d (averaged s)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => excess (averaged s)/d (averaged s)) (𝓝[>] 0) (𝓝 3) := by
  have ca : Continuous amp := by unfold amp; fun_prop
  have ct : Continuous trialSlope := by unfold trialSlope; fun_prop
  have a : Tendsto amp (𝓝[>] 0) (𝓝 0) := by
    simpa [show amp 0 = 0 by simp [amp]] using ca.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have t : Tendsto trialSlope (𝓝[>] 0) (𝓝 3) := by
    have e : trialSlope 0 = 3 := by simp [trialSlope,amp,sin_half]
    simpa only [e] using ct.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d (averaged s) ∧ d (averaged s) ≤ amp s ∧
      trialSlope s ≤ excess (averaged s)/d (averaged s) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos L_pos), t.eventually
      (Ioi_mem_nhds (by norm_num : (0:ℝ) < 3))] with s hs hq
    have lt : 0 < trialSlope s := hq
    have y : s ≤ L := by linarith [hs.2,L_pos]
    have ap : 0 < amp s := by
      have u := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (y.trans L_half_pi) hs.1
      rw [cos_zero] at u
      exact div_pos (sub_pos.mpr u) (by positivity)
    have low := avg_area_lower hs.1.le hs.2.le
    have dpos : 0 < d (averaged s) := by
      linarith [mul_pos lt ap,global_upper (averaged_width s)]
    have bd := (d_le_dist _).trans (avg_bound (s:=s) ⟨hs.1.le,y⟩)
    exact ⟨dpos,bd,(le_div_iff₀ dpos).mpr ((mul_le_mul_of_nonneg_left bd lt.le).trans low)⟩
  refine ⟨fun s => ⟨averaged_width s,threefold_of_period (averaged_period s)⟩,
    ev.mono fun _ h => h.1,?_,?_⟩
  · exact tendsto_const_nhds.squeeze' a (ev.mono fun _ h => h.1.le) (ev.mono fun _ h => h.2.1)
  · exact t.squeeze' tendsto_const_nhds (ev.mono fun _ h => h.2.2) (ev.mono fun s h =>
      (div_le_iff₀ h.1).mpr (global_upper (averaged_width s)))

end Reuleaux
