import Formalization.ReuleauxStability.AdjacentLimit
import Formalization.ReuleauxStability.SixLayers

/-! §4 in local coordinates. On the order interval of densities in [0,1]
the tests on bounded intervals suffice for weak-star convergence on
the whole ray. We also identify the endpoint in Lemma 4.2 directly
by a.e. vanishing of the truncated density. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

def LocalWeakStar (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :=
  Capped g ∧ ∀ R : ℝ, ∀ u : ℝ → ℝ, IntegrableOn u (Iic R) rayVolume →
    Tendsto (fun n => ∫ x in Iic R, u x*f n x ∂rayVolume) atTop
      (𝓝 (∫ x in Iic R, u x*g x ∂rayVolume))

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {R X : ℝ}

lemma WeakStar.local_tests (w : WeakStar f g) : LocalWeakStar f g := by
  refine ⟨w.1,fun R u h => ?_⟩
  have t := w.2 _ (h.integrable_indicator measurableSet_Iic)
  simp_rw [← indicator_mul_left,integral_indicator measurableSet_Iic] at t
  exact t

lemma LocalWeakStar.global_tests (l : LocalWeakStar f g) (h : ∀ᶠ n in atTop, Capped (f n)) :
    WeakStar f g := by
  refine ⟨l.1,fun u hu => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨v,hv,e,_,j⟩ := hu.exists_hasCompactSupport_integral_sub_le (show 0 < ε/4 by positivity)
  obtain ⟨R,b⟩ := (show IsCompact (tsupport v) from hv).bddAbove
  have eq (p : ℝ → ℝ) : (∫ x in Iic R, v x*p x ∂rayVolume) = ∫ x, v x*p x ∂rayVolume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have z : v x = 0 := by
      by_contra a
      exact hx (b (subset_tsupport v a))
    rw [z,zero_mul]
  have t := l.2 R v j.integrableOn
  simp_rw [eq] at t
  filter_upwards [Metric.tendsto_nhds.mp t (ε/4) (by positivity),h] with n a c
  have i := abs_le.mp ((c.test_error hu j).trans e)
  have k := abs_le.mp ((l.1.test_error hu j).trans e)
  rw [Real.dist_eq,abs_lt] at a ⊢
  constructor <;> linarith

def TruncatedEndpoint (g : ℝ → ℝ) (R X : ℝ) :=
  IsLeast {a | ∀ᵐ x ∂rayVolume, x ≤ R → a < x → g x = 0} X

lemma truncated_endpoint_iff (h : Capped g) :
    TruncatedEndpoint g R X ↔ Endpoint (core (distribution g) R) X := by
  have b := ray_cut h.domination R
  have := cap_finite b
  have a (y : ℝ) : core (distribution g) R ≤ box y ↔
      ∀ᵐ x ∂rayVolume, x ≤ R → y < x → g x = 0 := by
    rw [cap_cumulative b,cumulative,mass,measureReal_eq_measureReal_iff,
      ← ae_mem_iff_measure_eq measurableSet_Iic.nullMeasurableSet,core,
      ae_restrict_iff' measurableSet_Iic,distribution,ray_eq,ae_withDensity_iff' h.1.ennreal_ofReal]
    constructor
    · intro q
      filter_upwards [h.2,q] with x hx u
      intro i j
      by_contra z
      exact j.not_ge (u (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm z))).ne' i)
    intro q
    filter_upwards [q] with x hx
    intro i j
    exact le_of_not_gt fun l => i (by rw [hx j l,ENNReal.ofReal_zero])
  unfold Endpoint TruncatedEndpoint
  simp_rw [a]

variable {μ ν : ℕ → Measure ℝ} {s : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} {Y : ℝ}

lemma local_layer_of_tests (a : ∀ᶠ n in atTop, Half (μ n))
    (r : Tendsto s atTop (𝓝[>] 0))
    (l : LocalWeakStar (fun n => outward (μ n) (s n)) g) : LocalLayer μ s g :=
  ⟨a,r,l.global_tests ((a.and (scale_range r)).mono fun _ e => outward_capped e.1 e.2.1)⟩

theorem lemma_4_2_local (a : ∀ᶠ n in atTop, Half (μ n) ∧ Half (ν n))
    (r : Tendsto s atTop (𝓝[>] 0))
    (i : LocalWeakStar (fun n => outward (μ n) (s n)) g₁)
    (j : LocalWeakStar (fun n => outward (ν n) (s n)) g₂)
    (p : 0 < P (core (distribution g₁) R)) (q : 0 < P (core (distribution g₂) R))
    (e : TruncatedEndpoint g₁ R X) (d : TruncatedEndpoint g₂ R Y) :
    limsup (fun n => (stripQuotient (μ n) (ν n) R (s n) : EReal)) atTop ≤
      ((J (core (distribution g₁) R)+J (core (distribution g₂) R))/2 -
        (P (core (distribution g₁) R)+P (core (distribution g₂) R))*B X Y : ℝ) :=
  lemma_4_2 (local_layer_of_tests (a.mono fun _ w => w.1) r i)
    (local_layer_of_tests (a.mono fun _ w => w.2) r j) p q
    ((truncated_endpoint_iff i.1).mp e) ((truncated_endpoint_iff j.1).mp d)

/-- The endpoints needed in Lemma 4.2 exist under its two positivity
assumptions. No closure equation or balance of the masses is needed. -/
theorem adjacent_endpoint_bound (a : ∀ᶠ n in atTop, Half (μ n) ∧ Half (ν n))
    (r : Tendsto s atTop (𝓝[>] 0))
    (i : LocalWeakStar (fun n => outward (μ n) (s n)) g₁)
    (j : LocalWeakStar (fun n => outward (ν n) (s n)) g₂)
    (p : 0 < P (core (distribution g₁) R)) (q : 0 < P (core (distribution g₂) R)) :
    ∃ X Y, TruncatedEndpoint g₁ R X ∧ TruncatedEndpoint g₂ R Y ∧
      limsup (fun n => (stripQuotient (μ n) (ν n) R (s n) : EReal)) atTop ≤
        ((J (core (distribution g₁) R)+J (core (distribution g₂) R))/2 -
          (P (core (distribution g₁) R)+P (core (distribution g₂) R))*B X Y : ℝ) := by
  obtain ⟨X,u⟩ := endpoint_exists (ray_cut i.1.domination R) p
  obtain ⟨Y,v⟩ := endpoint_exists (ray_cut j.1.domination R) q
  have x := (truncated_endpoint_iff i.1).mpr u
  have y := (truncated_endpoint_iff j.1).mpr v
  exact ⟨X,Y,x,y,lemma_4_2_local a r i j p q x y⟩

theorem layer_data_local {K : ℕ → Body} {G : Fin 6 → ℝ → ℝ} (h : Small atTop K)
    (l : ∀ i, LocalWeakStar (fun n => outward (six (K n) i) (layerScale (K n))) (G i)) :
    LayerData K G := by
  apply layer_data h
  exact fun i => (local_layer_of_tests (h.good.mono fun _ w => six_half w.1 i) h.scale (l i)).weak

end Reuleaux
