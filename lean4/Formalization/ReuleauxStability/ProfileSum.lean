import Formalization.ReuleauxStability.BoundedProfiles

/-! §5, lines 602–609. Keep the three limiting first moments in the
bound. Splitting the moment between nodes or losing moment at infinity
decreases the upper bound. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {μ ν : Measure ℝ} {R b x y z : ℝ}
  {K : ℕ → Body} {g : Fin 6 → ℝ → ℝ}

lemma nodeTerm.full [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : nodeTerm μ ν R b)
    (e : mass μ = mass ν) (u : core μ R = μ) (v : core ν R = ν) :
    I μ + I ν + b ≤ gamma * √(P μ + P ν)^3 := by
  unfold nodeTerm at t
  rw [u,v] at t
  rcases t with ⟨a,rfl⟩|⟨p,_,X,Y,h,k,rfl⟩
  · rw [zero_of_mass_zero a,zero_of_mass_zero (e.symm.trans a)]
    simp [I,P]
  have l := (sharp_profile h k (cap_mass_pos h.1 p) e.symm).1
  unfold objective at l
  linarith only [l]

def nodeMoment (g : Fin 6 → ℝ → ℝ) (i j : Fin 6) :=
  P (distribution (g i)) + P (distribution (g j))

def profileCoefficient (g : Fin 6 → ℝ → ℝ) :=
  gamma * (√(nodeMoment g 0 5)^3 + √(nodeMoment g 2 1)^3 + √(nodeMoment g 4 3)^3)

private lemma root_cube (a : 0 ≤ x) (b : x ≤ 1) : √x^3 ≤ x := by
  rw [pow_succ,sq_sqrt a]
  exact mul_le_of_le_one_right a (sqrt_le_one.mpr b)

lemma profile_coefficient_bound (s : Small atTop K) (h : LayerConvergence K g) :
    profileCoefficient g ≤ gamma * (∑ i, P (distribution (g i))) ∧
      gamma * (∑ i, P (distribution (g i))) ≤ gamma := by
  have e := (layer_data_local s h).2.2.2.2.1
  refine ⟨mul_le_mul_of_nonneg_left ?_ gamma_pos.le,mul_le_of_le_one_right gamma_pos.le e⟩
  have n (i : Fin 6) : 0 ≤ P (distribution (g i)) :=
    integral_nonneg_of_ae (ae_mono (h i).1.domination
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ a => le_of_lt a))
  have t : ∑ i, P (distribution (g i)) =
      nodeMoment g 0 5 + nodeMoment g 2 1 + nodeMoment g 4 3 := by
    rw [sum_six]; unfold nodeMoment; ring
  rw [t] at e ⊢
  have a := show 0 ≤ nodeMoment g 0 5 from add_nonneg (n _) (n _)
  have b := show 0 ≤ nodeMoment g 2 1 from add_nonneg (n _) (n _)
  have c := show 0 ≤ nodeMoment g 4 3 from add_nonneg (n _) (n _)
  exact add_le_add (add_le_add (root_cube a (by linarith)) (root_cube b (by linarith)))
    (root_cube c (by linarith))

/-- The profile-dependent limsup bound includes the case with no active nodes.
No tightness of first moments is assumed. -/
theorem limiting_profile_bound (s : Small atTop K) (h : LayerConvergence K g) :
    limsup (fun n => (layerGain (K n) : EReal)) atTop ≤ (profileCoefficient g : EReal) ∧
      profileCoefficient g ≤ gamma := by
  have e := profile_coefficient_bound s h
  refine ⟨?_,e.1.trans e.2⟩
  by_contra! l
  have a : ∀ᶠ R in atTop, ∀ i, core (distribution (g i)) R = distribution (g i) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨X,x⟩ := bounded_limiting_layers s h l.le i
    filter_upwards [eventually_ge_atTop X] with R r
    exact Measure.restrict_eq_self_of_ae_mem ((ae_cap x).mono fun _ w => w.2.trans r)
  obtain ⟨R,f,b,c,d,u,v,w,t⟩ := (a.and (eventual_profile_truncation s h)).exists
  obtain ⟨m,p,q,r,_⟩ := layer_data_local s h
  have fin (i : Fin 6) := (m i).1
  have i := u.full p (f 0) (f 5)
  have j := v.full q (f 2) (f 1)
  have k := w.full r (f 4) (f 3)
  apply l.not_ge
  apply t.trans
  apply EReal.coe_le_coe_iff.mpr
  rw [profileEnergy,sum_six]
  unfold profileCoefficient nodeMoment
  linarith only [i,j,k]

end Reuleaux
