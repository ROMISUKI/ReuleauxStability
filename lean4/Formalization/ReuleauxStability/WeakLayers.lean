import Formalization.ReuleauxStability.StripComparison
import Formalization.ReuleauxStability.Density

/-! Sequential compactness for a finite collection of rescaled densities.
The mass bound gives a single global L² ball. Testing the weak limit on
indicators gives the order interval [0,1], then L¹ approximation gives
weak-star convergence even for tests on the entire positive half-line. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal

abbrev RayL2 := Lp ℝ 2 rayVolume
def Capped (g : ℝ → ℝ) : Prop :=
  AEMeasurable g rayVolume ∧ ∀ᵐ x ∂rayVolume, g x ∈ Icc (0:ℝ) 1
def WeakStar (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  Capped g ∧ ∀ u : ℝ → ℝ, Integrable u rayVolume →
    Tendsto (fun i => ∫ x, u x*f i x ∂rayVolume) atTop (𝓝 (∫ x, u x*g x ∂rayVolume))

variable {μ : Measure ℝ} {s : ℝ} {g u v : ℝ → ℝ}

lemma outward_capped (h : Half μ) (p : 0 < s) : Capped (outward μ s) := by
  refine ⟨(outward_integrable h p).aemeasurable,?_⟩
  have a : ∀ᵐ x : ℝ, x ∈ Ioi (0:ℝ) → μ.rnDeriv rayVolume x ≤ 1 :=
    (ae_restrict_iff' measurableSet_Ioi).mp (Measure.rnDeriv_le_one_of_le (half_ray h))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) p.ne').ae a] with x hx
  intro hx'
  have e : μ.rnDeriv rayVolume (s*x) ≤ 1 := hx (mul_pos p hx')
  exact ⟨ENNReal.toReal_nonneg,by simpa [outward] using ENNReal.toReal_mono ENNReal.one_ne_top e⟩

lemma Capped.mul (h : Capped g) (a : Integrable u rayVolume) :
    Integrable (fun x => u x*g x) rayVolume := by
  apply a.mono (a.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
  filter_upwards [h.2] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g x),abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

lemma Capped.test_error (h : Capped g) (a : Integrable u rayVolume) (b : Integrable v rayVolume) :
    |(∫ x, u x*g x ∂rayVolume) - ∫ x, v x*g x ∂rayVolume| ≤ ∫ x, ‖u x-v x‖ ∂rayVolume := by
  rw [← integral_sub (h.mul a) (h.mul b),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (a.sub b).norm
  filter_upwards [h.2] with x hx
  rw [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_eq_abs (g x),abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

lemma outward_ball (h : Half μ) (p : 0 < s) (w : W μ ≤ s^2) :
    ∃ f : RayL2, f =ᵐ[rayVolume] outward μ s ∧ ‖f‖ ≤ 4 := by
  have i := outward_integrable h p
  have a := outward_capped h p
  have j : MemLp (outward μ s) 2 rayVolume := by
    apply (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr
    apply i.mono' (i.aestronglyMeasurable.pow 2)
    filter_upwards [a.2] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_of_le_one_right hx.1 hx.2
  let f := j.toLp (outward μ s)
  refine ⟨f,j.coeFn_toLp,?_⟩
  have y : mass μ/s ≤ 14 := by
    rw [div_le_iff₀ p]
    exact (mass_sqrt (half_cap h)).trans (mul_le_mul_of_nonneg_left
      ((sqrt_le_iff).mpr ⟨p.le,w⟩) (by norm_num))
  have e : ‖f‖^2 ≤ mass μ/s := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,← outward_mass h p]
    apply integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) f f) i.abs
    filter_upwards [j.coeFn_toLp,a.2] with x hx hv
    rw [real_inner_self_eq_norm_sq,show f x = outward μ s x from hx,Real.norm_eq_abs,
      abs_of_nonneg hv.1,sq]
    exact mul_le_of_le_one_right hv.1 hv.2
  nlinarith

lemma weak_capped {f : ℕ → RayL2} {r : RayL2}
    (p : ∀ᶠ n in atTop, Capped (f n))
    (l : ∀ y : RayL2, Tendsto (fun n => ⟪f n,y⟫) atTop (𝓝 ⟪r,y⟫)) :
    Capped r := by
  have a (t : Set ℝ) (ht : MeasurableSet t) (b : rayVolume t < ∞) :
      0 ≤ ∫ x in t, r x ∂rayVolume ∧
      (∫ x in t, r x ∂rayVolume) ≤ ∫ _ in t, (1:ℝ) ∂rayVolume := by
    have e := l (indicatorConstLp 2 ht b.ne (1:ℝ))
    have ht' (z : RayL2) : ⟪z,indicatorConstLp 2 ht b.ne (1:ℝ)⟫ =
        ∫ x in t, z x ∂rayVolume := by
      rw [real_inner_comm,L2.inner_indicatorConstLp_one]
    simp_rw [ht'] at e
    refine ⟨ge_of_tendsto e (p.mono fun n h =>
      integral_nonneg_of_ae (ae_restrict_of_ae (h.2.mono fun _ y => y.1))),?_⟩
    apply le_of_tendsto e
    filter_upwards [p] with n h
    exact integral_mono_ae (integrableOn_Lp_of_measure_ne_top (f n) (by norm_num) b.ne)
      (integrableOn_const b.ne) (ae_restrict_of_ae (h.2.mono fun _ y => y.2))
  have i (t : Set ℝ) (b : rayVolume t < ∞) : IntegrableOn r t rayVolume :=
    integrableOn_Lp_of_measure_ne_top r (by norm_num) b.ne
  have nn : 0 ≤ᵐ[rayVolume] r := ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun t _ b => i t b) (fun t ht b => (a t ht b).1)
  have le : 0 ≤ᵐ[rayVolume] (fun x => 1-r x) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · exact fun t _ b => (integrableOn_const b.ne).sub (i t b)
    intro t ht b
    rw [integral_sub (integrableOn_const b.ne) (i t b)]
    exact sub_nonneg.mpr (a t ht b).2
  exact ⟨(Lp.stronglyMeasurable r).aemeasurable,(nn.and le).mono fun _ y => ⟨y.1,sub_nonneg.mp y.2⟩⟩

lemma weak_tests {f : ℕ → RayL2} {r : RayL2} {q : ℕ → ℝ → ℝ}
    (p : ∀ᶠ n in atTop, Capped (q n) ∧ f n =ᵐ[rayVolume] q n)
    (l : ∀ y : RayL2, Tendsto (fun n => ⟪f n,y⟫) atTop (𝓝 ⟪r,y⟫)) :
    WeakStar q r := by
  have ar : Capped r := weak_capped (p.mono fun n hn =>
    ⟨(Lp.stronglyMeasurable _).aemeasurable,(hn.2.and hn.1.2).mono fun _ y => y.1.symm ▸ y.2⟩) l
  refine ⟨ar,fun u hu => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨v,hv,e,c,j⟩ := hu.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/4 by positivity)
  have h : MemLp v 2 rayVolume := c.memLp_of_hasCompactSupport hv
  have t := (Metric.tendsto_nhds.mp (l (h.toLp v))) (ε/4) (by positivity)
  have a (z : RayL2) : ⟪z,h.toLp v⟫ = ∫ x, v x*z x ∂rayVolume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  filter_upwards [t,p] with n hn pn
  have b : (∫ x, v x*f n x ∂rayVolume) = ∫ x, v x*q n x ∂rayVolume :=
    integral_congr_ae (pn.2.mono fun _ hx => congrArg (_ * ·) hx)
  rw [a,a,b,Real.dist_eq,abs_lt] at hn
  rw [Real.dist_eq,abs_lt]
  have e₁ := abs_le.mp ((pn.1.test_error hu j).trans e)
  have e₂ := abs_le.mp ((ar.test_error hu j).trans e)
  constructor <;> linarith

theorem weak_subsequence {α : Type} [Fintype α] (μ : ℕ → α → Measure ℝ) (s : ℕ → ℝ)
    (p : ∀ᶠ n in atTop, 0 < s n ∧ ∀ i, Half (μ n i) ∧ W (μ n i) ≤ s n^2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : α → ℝ → ℝ, ∀ i,
      WeakStar (fun n => outward (μ (φ n) i) (s (φ n))) (g i) := by
  classical
  let K := (WeakDual.toStrongDual : WeakDual ℝ RayL2 → StrongDual ℝ RayL2) ⁻¹'
    Metric.closedBall 0 4
  have kc : IsCompact K := WeakDual.isCompact_closedBall _ _
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology RayL2 := Lp.SecondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp kc
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ RayL2 K kc
  have e (n : ℕ) (i : α) : ∃ f : RayL2, ‖f‖ ≤ 4 ∧ (0 < s n → Half (μ n i) →
      W (μ n i) ≤ s n^2 → f =ᵐ[rayVolume] outward (μ n i) (s n)) := by
    by_cases h : 0 < s n ∧ Half (μ n i) ∧ W (μ n i) ≤ s n^2
    · obtain ⟨f,a,b⟩ := outward_ball h.2.1 h.1 h.2.2
      exact ⟨f,b,fun _ _ _ => a⟩
    exact ⟨0,by simp,fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose f b d using e
  let T := InnerProductSpace.toDual ℝ RayL2
  let U (n : ℕ) (i : α) : K := ⟨(T (f n i)).toWeakDual,by
    change T (f n i) ∈ Metric.closedBall (0 : StrongDual ℝ RayL2) 4
    rw [Metric.mem_closedBall,dist_zero_right,T.norm_map]
    exact b n i⟩
  obtain ⟨r,φ,u,t⟩ := CompactSpace.tendsto_subseq U
  refine ⟨φ,u,fun i => T.symm (r i).val.toStrongDual,fun i => ?_⟩
  apply weak_tests (f:=fun n => f (φ n) i)
  · filter_upwards [u.tendsto_atTop.eventually p] with n hn
    exact ⟨outward_capped (hn.2 i).1 hn.1,d _ i hn.1 (hn.2 i).1 (hn.2 i).2⟩
  intro y
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous y).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp t i)

end Reuleaux
