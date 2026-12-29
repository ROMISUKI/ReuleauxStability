import Formalization.ReuleauxStability.TruncatedProfiles

/-! A finite lower bound on the rescaled gain excludes unbounded
limiting supports. In particular this applies on every subsequence
used for the upper bound in §5. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {μ ν : Measure ℝ} {X Y R b C : ℝ}

lemma endpoint_second (h : μ ≤ box X) : J μ ≤ X*P μ := by
  have i : Integrable (fun x => x) μ :=
    Integrable.mono_measure (continuous_id.intervalIntegrable (μ:=volume) 0 X).1 h
  have j : Integrable (fun x => x^2) μ :=
    Integrable.mono_measure
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable (μ:=volume) 0 X).1 h
  rw [J,P,← integral_const_mul]
  apply integral_mono_ae j (i.const_mul _)
  filter_upwards [ae_cap h] with x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right hx.2 hx.1

lemma B_lower (X Y : ℝ) : X/2 + Y/3 ≤ B X Y := by
  have e : X+Y/2 ≤ N X Y := by
    rw [N]
    exact le_sqrt_of_sq_le (by nlinarith only [sq_nonneg Y])
  unfold B
  linarith

/-- The ordered endpoint estimate of lines 593–598. -/
lemma brace_ordered (h : μ ≤ box X) (k : ν ≤ box Y)
    (m : 0 ≤ P μ + P ν) :
    (J μ + J ν)/2 - (P μ + P ν)*B X Y ≤
      -P ν*(X-Y)/2 - (P μ+P ν)*Y/3 := by
  linarith only [endpoint_second h,endpoint_second k,
    mul_le_mul_of_nonneg_left (B_lower X Y) m]

lemma brace_cross (h : Endpoint μ X) (k : Endpoint ν Y) (p : 0 < P μ) (q : 0 < P ν) :
    (J μ + J ν)/2 - (P μ + P ν)*B X Y ≤ -(P ν*X + P μ*Y)/3 := by
  have l := B_lower X Y
  have r := B_lower Y X
  rw [B,N_swap X Y,add_comm Y X,← B] at r
  linarith only [endpoint_second h.1,endpoint_second k.1,mul_le_mul_of_nonneg_left l p.le,
    mul_le_mul_of_nonneg_left r q.le]

lemma nodeTerm.nonpos (h : nodeTerm μ ν R b) : b ≤ 0 := by
  rcases h with ⟨_,rfl⟩|⟨p,q,X,Y,x,y,rfl⟩
  · exact le_rfl
  exact (brace_cross x y p q).trans (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg (mul_pos q (x.pos p)).le (mul_pos p (y.pos q)).le)) (by norm_num))

private lemma cap_of_cores [IsFiniteMeasure μ] (h : μ ≤ rayVolume)
    (a : ∀ᶠ R in atTop, core μ R ≤ box X) : μ ≤ box X := by
  have e : ∀ᶠ R in atTop, μ (Iic R) = μ (Iic X) := by
    filter_upwards [a,eventually_ge_atTop X] with R u v
    have i := (core_core μ v).symm.trans
      (show core (core μ R) X = core μ R from
        Measure.restrict_eq_self_of_ae_mem ((ae_cap u).mono fun _ y => y.2))
    have j := congrArg (fun σ : Measure ℝ => σ univ) i.symm
    simpa only [core,Measure.restrict_apply_univ] using j
  have f : μ (Iic X) = μ univ :=
    tendsto_nhds_unique tendsto_const_nhds ((tendsto_measure_Iic_atTop μ).congr' e)
  have g := (ae_mem_iff_measure_eq measurableSet_Iic.nullMeasurableSet).mpr f
  exact (Measure.restrict_eq_self_of_ae_mem g).symm.le.trans (ray_cut h X)

lemma zero_of_mass_zero [IsFiniteMeasure μ] (e : mass μ = 0) : μ = 0 :=
  Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp e)

private lemma cap_radius {u v w : ℝ} (p : 0 < u) (q : u/2 < v) (x : 0 < X)
    (a : 0 < w) (e : -C ≤ -(v*X+w)/3) : X ≤ 6*C/u := by
  rw [le_div_iff₀ p]
  linarith only [e,a,mul_lt_mul_of_pos_right q x]

variable {K : ℕ → Body} {g : Fin 6 → ℝ → ℝ} {i j : Fin 6}

private lemma pair_bounded (h : LayerConvergence K g) (s : Small atTop K)
    (m : mass (distribution (g i)) = mass (distribution (g j)))
    (a : ∀ᶠ R in atTop, ∃ b, nodeTerm (distribution (g i)) (distribution (g j)) R b ∧ -C ≤ b) :
    (∃ X, distribution (g i) ≤ box X) ∧ (∃ Y, distribution (g j) ≤ box Y) := by
  have u := h.tight s i
  have v := h.tight s j
  have := u.finite
  have := v.finite
  have r := (h i).1.domination
  have t := (h j).1.domination
  rcases (show 0 ≤ mass (distribution (g i)) from measureReal_nonneg).eq_or_lt with e|p
  · rw [zero_of_mass_zero e.symm,zero_of_mass_zero (m.symm.trans e.symm)]
    exact ⟨⟨0,fun _ => bot_le⟩,⟨0,fun _ => bot_le⟩⟩
  have c := positive_ray_moment r u.integrable p
  have d := positive_ray_moment t v.integrable (p.trans_eq m)
  have k : ∀ᶠ R in atTop,
      core (distribution (g i)) R ≤ box (6*C/P (distribution (g j))) ∧
      core (distribution (g j)) R ≤ box (6*C/P (distribution (g i))) := by
    filter_upwards [a,u.first_moment.eventually (Ioi_mem_nhds (half_lt_self c)),
      v.first_moment.eventually (Ioi_mem_nhds (half_lt_self d))] with R w a₁ b₁
    obtain ⟨b,term,l⟩ := w
    rcases term with ⟨e,_⟩|⟨y,z,X,Y,f,k,rfl⟩
    · exact (p.ne' e).elim
    have q := l.trans (brace_cross f k y z)
    have x₀ := f.pos y
    have y₀ := k.pos z
    constructor
    · apply f.1.trans
      apply Measure.restrict_mono (Ioc_subset_Ioc le_rfl _) le_rfl
      exact cap_radius d b₁ x₀ (mul_pos y y₀) q
    apply k.1.trans
    apply Measure.restrict_mono (Ioc_subset_Ioc le_rfl _) le_rfl
    rw [add_comm] at q
    exact cap_radius c a₁ y₀ (mul_pos z x₀) q
  exact ⟨⟨_,cap_of_cores r (k.mono fun _ e => e.1)⟩,⟨_,cap_of_cores t (k.mono fun _ e => e.2)⟩⟩

/-- The limsup need only be bounded below by some real number. -/
theorem bounded_limiting_layers (s : Small atTop K) (h : LayerConvergence K g)
    (l : (C : EReal) ≤ limsup (fun n => (layerGain (K n) : EReal)) atTop) :
    ∀ i, ∃ X, distribution (g i) ≤ box X := by
  obtain ⟨_,p,q,r,_⟩ := layer_data_local s h
  let kept := fun (i j : Fin 6) (R : ℝ) => ∃ b,
    nodeTerm (distribution (g i)) (distribution (g j)) R b ∧ -(profileEnergy g-C) ≤ b
  have a : ∀ᶠ R in atTop, kept 0 5 R ∧ kept 2 1 R ∧ kept 4 3 R := by
    filter_upwards [eventual_profile_truncation s h] with R y
    obtain ⟨a,b,c,u,v,w,e⟩ := y
    have z := EReal.coe_le_coe_iff.mp (l.trans e)
    exact ⟨⟨a,u,by linarith only [z,v.nonpos,w.nonpos]⟩,
      ⟨b,v,by linarith only [z,u.nonpos,w.nonpos]⟩,⟨c,w,by linarith only [z,u.nonpos,v.nonpos]⟩⟩
  have i := pair_bounded h s p (a.mono fun _ e => e.1)
  have j := pair_bounded h s q (a.mono fun _ e => e.2.1)
  have k := pair_bounded h s r (a.mono fun _ e => e.2.2)
  intro n
  fin_cases n
  · exact i.1
  · exact j.2
  · exact j.1
  · exact k.2
  · exact k.1
  exact i.2

end Reuleaux
