import Formalization.ReuleauxStability.AngularTails

/-! Both angular criteria hold for the same choice of matched positions,
and for any such choice that converges to the reference triangle. -/
noncomputable section
namespace Reuleaux
open Real Set Filter MeasureTheory
open scoped Topology

theorem matched_angular_criteria (K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
    (p : ∀ i, 0 < d (K i)) (g : ℕ → Motion)
    (n : ∀ᶠ i in atTop, Nodes (moved (K i) (g i)))
    (t : Tendsto (fun i => dist (moved (K i) (g i)) triangle) atTop (𝓝 0)) :
    let A := fun i => moved (K i) (g i)
    (∀ᶠ i in atTop, IsProbabilityMeasure (angularLaw (A i))) ∧
    (Tendsto (fun i => excess (K i)/d (K i)) atTop (𝓝 leading) ↔
      Tendsto (fun i => minGap (A i)) atTop (𝓝 0)) ∧
    (Tendsto (fun i => gain (K i)) atTop (𝓝 beta) ↔
      ∃ z : ℕ → ℝ, (∀ i, SwitchAngle (z i)) ∧ ∀ R : ℝ, 1 < R →
        Tendsto (fun i => tailEvent (A i) (z i) (R*√(2*d (K i)))/√(d (K i))) atTop (𝓝 0)) := by
  let A := fun i => moved (K i) (g i)
  have a (i : ℕ) : UnitWidth (A i) := (h i).move _
  have e (i : ℕ) : d (A i) = d (K i) := orbit_invariant ..
  have q (i : ℕ) : 0 < d (A i) := (p i).trans_eq (e i).symm
  have b : Small atTop A := by
    refine ⟨n.mono fun i v => ⟨a i,v,q i⟩,?_⟩
    have l := t.const_mul π
    rw [mul_zero] at l
    exact tendsto_const_nhds.squeeze' l (Eventually.of_forall fun i => sectorMass_nonneg (a i))
      (n.mono fun i v => actual_mass_bound (a i) v)
  have u := first_order_iff K g (n.mono fun i v => ⟨h i,p i,v⟩) t
  have y : (fun i => gain (K i)) = fun i => gain (A i) := by
    funext i
    rw [gain,gain,e,show excess (A i) = excess (K i) from moved_excess ..]
  refine ⟨n.mono fun i v => (matched_probability (a i) v (q i)).1,u.trans
    (tendsto_congr' (Eventually.of_forall fun i => (minGap_eq (a i)).symm)),?_⟩
  rw [y,matched_tails b]
  constructor
  · rintro ⟨T,r,l⟩
    choose z m f using fun i => (r i).switch (a i)
    refine ⟨z,m,fun R hR => (l R hR).congr' ?_⟩
    simpa only [e,distanceScale] using switch_limit a n b.d_zero r f R
  rintro ⟨z,m,l⟩
  choose T r f using fun i => (m i).relabel (a i)
  refine ⟨T,r,fun R hR => (l R hR).congr' ?_⟩
  simpa only [e,distanceScale] using (switch_limit a n b.d_zero r f R).symm

end Reuleaux
