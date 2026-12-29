import Formalization.ReuleauxStability.TailJoint
import Formalization.ReuleauxStability.TailLimits

/-! Corollary 5.3. The moving switch is chosen once, independently of R.
The matched statement works for any small matched representatives. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real Filter
open scoped Topology

variable {μ ν : Measure ℝ} {s δ : ℝ}

lemma full_core_mass (h : μ ≤ ν) (k : ν ≤ box L) (s : ℝ) :
    mass (core μ s) ≤ mass (core ν s) := by
  have := cap_finite (show core ν s ≤ box L from Measure.restrict_le_self.trans k)
  have e : core μ s ≤ core ν s := Measure.restrict_mono_measure h _
  exact ENNReal.toReal_mono (measure_ne_top _ _) (e _)

lemma full_core_cost (h : μ ≤ box L) (p : s ∈ halfSector) :
    kappa*s^2/2-2*s^3-2*s*(s-mass (core μ s)) ≤ W (core μ s) := by
  let ν := box s-core μ s
  have a : core μ s ≤ box s := cap_restrict h s
  have := cap_finite a
  have b := box_cap (half_sector p)
  have l : ν ≤ box s := sub_cap a b
  have := cap_finite l
  have e : ν+core μ s = box s := Measure.sub_add_cancel_of_le a
  have i := l.trans b
  have m : mass ν+mass (core μ s) = s := by
    apply Eq.trans _ (mass_box p.1)
    rw [← e,mass,mass,mass,measureReal_def,measureReal_def,measureReal_def,
      add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have f := add_W i (a.trans b)
  rw [e] at f
  have z := integral_mono_ae (integrable_sector i continuous_w) (integrable_const (2*s))
    (show ∀ᵐ x ∂ν, w x ≤ 2*s by
      filter_upwards [ae_sector i,ae_cap l] with x hx q
      linarith only [(weight_comparable hx).2,min_le_left x (L-x),q.2])
  rw [integral_const,smul_eq_mul,← mass,← W] at z
  linarith only [f,z,congrArg (fun t => s*t) m,(box_cost p).1]

lemma Window.tail {A : Body} (u : Window s δ) (w : UnitWidth A) (r : s = layerScale A)
    (m : (1-δ/16)*s ≤ mass (core (μ₀ A) s)) (n : (1-δ/16)*s ≤ mass (core (incident A) s)) :
    tailWeight A s ≤ δ*s^2 := by
  have a := tail_split w s
  rw [layer_mass w,← r] at a
  have y : 8*s ≤ δ := by nlinarith [u.tiny,u.pos,u.tol,u.bound]
  linarith only [a,full_core_cost (μ:=μ₀ A) w.defect_cap u.small,
    full_core_cost (incident_cap w) u.small,mul_le_mul_of_nonneg_left m u.pos.le,
    mul_le_mul_of_nonneg_left n u.pos.le,mul_le_mul_of_nonneg_right y (sq_nonneg s),
    mul_nonneg u.tol.le (sq_nonneg s)]

variable {ι : Type*} {F : Filter ι} {K T : ι → Body} {r : ι → ℝ}

lemma core_fill {f : ι → Measure ℝ} (a : ∀ᶠ i in F, Half (f i))
    (h : LayerLimit F f r (step 1) (1/2)) (l : Tendsto r F (𝓝[>] 0)) (p : 0 < δ) :
    ∀ᶠ i in F, (1-δ/16)*r i ≤ mass (core (f i) (r i)) := by
  filter_upwards [a,scale_range l,h.2.1.eventually (Iio_mem_nhds
    (show 0 < δ/16 by positivity))] with i hf t e
  change (∫ x, |outward (f i) (r i) x-step 1 x| ∂rayVolume) < δ/16 at e
  rw [outward_error hf t.1,div_lt_iff₀ t.1,discrepancy] at e
  linarith only [e,show 0 ≤ mass (outside (f i) (r i)) from measureReal_nonneg]

lemma Small.necessary (h : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta))
    (l : Selected F K (fun i => layerScale (K i))) : Thin F K := by
  intro R hR
  let η := min (1/4) ((R-1)/2)
  have a : 0 < η := lt_min (by norm_num) (by linarith)
  have b : η ≤ 1/4 := min_le_left ..
  have c : 1+2*η ≤ R := by linarith [show η ≤ (R-1)/2 from min_le_right ..]
  apply tendsto_order.mpr
  constructor
  · intro d hd
    filter_upwards [h.good,scale_range h.scale] with i w p
    exact hd.trans_le (div_nonneg (tail_nn w.1 _) (pow_nonneg p.1.le 3))
  intro d hd
  let δ := min (1/10000) (min (η/1000) (d*η/6000))
  have p : 0 < δ := by unfold δ; positivity
  have q : δ ≤ 1/10000 := min_le_left ..
  have x : 1000*δ ≤ η := by linarith [show δ ≤ η/1000 from (min_le_right ..).trans (min_le_left ..)]
  have y : 6000*δ ≤ d*η := by linarith [show δ ≤ d*η/6000 from (min_le_right ..).trans (min_le_right ..)]
  have α := core_fill (h.good.mono fun _ w => front_cap w.1) l.1 h.scale p
  have β := core_fill (h.good.mono fun _ w => back_cap w.1) l.2.1 h.scale p
  filter_upwards [h.good,scale_range h.scale,α,β,h.scale.eventually
    (Ioo_mem_nhdsGT (show 0 < δ^2/1000 by positivity)),(h.linear_gain g).eventually
      (Ioi_mem_nhds (show gamma-δ < gamma by linarith))] with i w t m n z u
  have r := t.1
  have o : Window (layerScale (K i)) δ := ⟨r,t.2.1,p,q,by linarith [z.2]⟩
  have m₁ := m.trans (full_core_mass (show front (K i) ≤ μ₀ (K i) from Measure.restrict_le_self)
    w.1.defect_cap _)
  have m₂ := n.trans (full_core_mass (show rear (K i) ≤ incident (K i) from
    Measure.map_mono Measure.restrict_le_self (by fun_prop)) (incident_cap w.1) _)
  have i₁ := o.tail w.1 rfl m₁ m₂
  have i₂ := mul_nonneg p.le r.le
  rw [div_lt_iff₀ (pow_pos r 3)]
  by_contra! e
  exact (show gamma-δ < linearGain (K i) from u).not_ge (tail_penalty w.1 w.2.1 o rfl
    (by linarith only [i₂,m₁]) (by linarith only [i₂,m₂]) i₁ a x b
    (mul_le_mul_of_nonneg_right c r.le)
    (by linarith only [mul_le_mul_of_nonneg_left e a.le,mul_le_mul_of_nonneg_right y (pow_nonneg r.le 3)]))

lemma Small.relabel (h : Small F K) (r : ∀ i, Relabel (K i) (T i)) :
    Small F T ∧ (∀ᶠ i in F, layerScale (K i) = layerScale (T i)) ∧
      (fun i => gain (K i)) =ᶠ[F] fun i => gain (T i) := by
  have a := h.good.mono fun i v => (r i).data v.1 v.2.1
  refine ⟨⟨(h.good.and a).mono fun _ v => ⟨v.2.1,v.2.2.1,
    v.1.2.2.trans_eq v.2.2.2.2.1.symm⟩,h.small.congr' (a.mono fun _ v => v.2.2.1.symm)⟩,
    a.mono fun _ v => by rw [layerScale,layerScale,v.2.2.1],?_⟩
  filter_upwards [a] with i v
  rw [gain,gain,v.2.2.2.1,v.2.2.2.2]

theorem matched_tails (h : Small F K) :
    Tendsto (fun i => gain (K i)) F (𝓝 beta) ↔
      ∃ T : ι → Body, (∀ i, Relabel (K i) (T i)) ∧ TailCondition F T := by
  constructor
  · intro g
    choose T a b using fun i => best_node (K i)
    obtain ⟨e,y,z⟩ := h.relabel a
    have m : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ᶠ i in F, (1-θ)*layerScale (T i) < nodeMass (T i) := by
      intro θ p q
      filter_upwards [h.chosen g b p q,y] with i v u
      rwa [← u]
    have l := selection_of_mass e m e.scale (tendsto_const_nhds.congr'
      ((scale_range e.scale).mono fun _ u => (div_self u.1.ne').symm))
    exact ⟨T,a,e.tails (g.congr' z) (e.necessary (g.congr' z) l)⟩
  · rintro ⟨T,r,y⟩
    obtain ⟨e,_,z⟩ := h.relabel r
    exact (e.sufficient (e.thin y)).congr' z.symm

theorem corollary_5_3 (K : ℕ → Body) (h : ∀ i, UnitWidth (K i)) (p : ∀ i, 0 < d (K i))
    (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    ∃ g : ℕ → Motion,
      (∀ᶠ i in atTop, Nodes (moved (K i) (g i)) ∧ dist (moved (K i) (g i)) triangle ≤ 245*d (K i)) ∧
      (Tendsto (fun i => gain (K i)) atTop (𝓝 beta) ↔
        ∃ T : ℕ → Body, (∀ i, Relabel (moved (K i) (g i)) (T i)) ∧
          ∀ R : ℝ, 1 < R → Tendsto (fun i =>
            tailFraction (T i) (R*√(2*d (T i)))/√(d (T i))) atTop (𝓝 0)) := by
  obtain ⟨g,a,_⟩ := first_order_extremizers K h p t
  let U := fun i => moved (K i) (g i)
  have b : Small atTop U := by
    refine ⟨a.mono fun i hi => ⟨(h i).move _,hi.1,(p i).trans_eq (orbit_invariant ..).symm⟩,?_⟩
    have l := (tendsto_const_nhds (x:=245*π)).mul t
    rw [mul_zero] at l
    apply tendsto_const_nhds.squeeze' l (Eventually.of_forall fun i => sectorMass_nonneg ((h i).move _))
    filter_upwards [a] with i w
    exact (actual_mass_bound ((h i).move _) w.1).trans
      ((mul_le_mul_of_nonneg_left w.2 pi_pos.le).trans_eq (by ring))
  refine ⟨g,a,?_⟩
  simpa only [U,gain,TailCondition,distanceScale,moved_excess,d,orbit_invariant] using matched_tails b

end Reuleaux
