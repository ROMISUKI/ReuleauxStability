import Formalization.ReuleauxStability.Moments

/-! Lemma 5.1, without normalization. A density is initially represented by
the measure `g(x) dx`; the last theorem uses a.e. statements about functions. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Filter

def B (X Y : ℝ) := (X + Y) / 6 + N X Y / 3
def gamma : ℝ := (2 - Real.sqrt 3) / 3
def objective (μ ν : Measure ℝ) (X Y : ℝ) :=
  (I μ + J μ / 2) + (I ν + J ν / 2) - (P μ + P ν) * B X Y

lemma gamma_pos : 0 < gamma := by
  unfold gamma
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma N_div {p : ℝ} (X Y : ℝ) (hp : 0 < p) :
    N (X/p) (Y/p) = N X Y / p := by
  unfold N
  rw [show (X/p)^2 + X/p*(Y/p) + (Y/p)^2 = (X^2+X*Y+Y^2)/p^2 by ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]

lemma homogeneous_profile {m u v X Y p : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < p) (he : m*(m+u+v) = p^2) (hX : m+u ≤ X) (hY : m+v ≤ Y) :
    let E := m*p^2 + m*(X*u+Y*v)/2 - p^2*B X Y
    E ≤ gamma*p^3 ∧ (gamma*p^3 ≤ E → m = p ∧ u = 0 ∧ v = 0) := by
  have eq : m/p * (m/p+u/p+v/p) = 1 := by field_simp; nlinarith only [he]
  have ex : m/p+u/p ≤ X/p := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hX hp.le
  have ey : m/p+v/p ≤ Y/p := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hY hp.le
  have s := profile_bound (div_pos hm hp) (div_nonneg hu hp.le) (div_nonneg hv hp.le)
    eq ex ey
  have e : m*p^2 + m*(X*u+Y*v)/2 - p^2*B X Y =
      F (m/p) (u/p) (v/p) (X/p) (Y/p) * p^3 := by
    unfold F B
    rw [N_div _ _ hp]
    field_simp
    ring
  dsimp only
  rw [e]
  refine ⟨mul_le_mul_of_nonneg_right s.1 (by positivity), fun le => ?_⟩
  obtain ⟨a,b,c⟩ := s.2 (le_antisymm s.1 (le_of_mul_le_mul_right le (by positivity)))
  exact ⟨(div_eq_one_iff_eq hp.ne').mp a,
    (div_eq_zero_iff.mp b).resolve_right hp.ne', (div_eq_zero_iff.mp c).resolve_right hp.ne'⟩

variable {μ ν : Measure ℝ} {m X Y : ℝ}

theorem bounded_layer (h : μ ≤ box X) (hm : 0 < m) (he : mass μ = m) :
    ∃ u : ℝ, 0 ≤ u ∧ m+u ≤ X ∧ P μ = m^2/2+m*u ∧
      I μ + J μ / 2 ≤ m^3/2 + (m+X/2)*m*u ∧ (u = 0 → μ = box m) := by
  obtain ⟨T⟩ := transport_exists h hm he
  let u := (∫ t in (0:ℝ)..m, T.r t - t) / m
  have hi : (∫ t in (0:ℝ)..m, T.r t - t) = m*u :=
    (mul_div_cancel₀ _ hm.ne').symm
  obtain ⟨hu,hX,hE⟩ := layer hm T.shift T.cap hi
  refine ⟨u,hu,hX,?_,?_,?_⟩
  · rw [T.moment hm.le, hi]
  · rw [T.total hm.le]
    exact hE
  · intro e
    apply T.rigid hm.le
    rw [hi,e,mul_zero]

theorem sharp_profile_cap (h : μ ≤ box X) (k : ν ≤ box Y)
    (hm : 0 < mass μ) (hk : mass ν = mass μ) :
    let p := Real.sqrt (P μ + P ν)
    0 < p ∧ objective μ ν X Y ≤ gamma * p^3 ∧
    (gamma * p^3 ≤ objective μ ν X Y → μ = box p ∧ ν = box p) := by
  let m := mass μ
  obtain ⟨u,hu,hX,pu,eu,ru⟩ := bounded_layer h hm rfl
  obtain ⟨v,hv,hY,pv,ev,rv⟩ := bounded_layer k hm hk
  have e : m*(m+u+v) = P μ + P ν := by unfold m; rw [pu, pv]; ring
  have pos : 0 < P μ + P ν := by
    rw [← e]
    have h0 : 0 < m := hm
    positivity
  let p := Real.sqrt (P μ + P ν)
  have hp : 0 < p := Real.sqrt_pos.mpr pos
  have sq : p^2 = P μ + P ν := Real.sq_sqrt pos.le
  have s := homogeneous_profile hm hu hv hp (e.trans sq.symm) hX hY
  have le : objective μ ν X Y ≤ m*p^2 + m*(X*u+Y*v)/2 - p^2*B X Y := by
    unfold objective
    rw [sq]
    refine sub_le_sub ?_ (le_refl _)
    unfold m
    nlinarith only [eu,ev,congrArg (fun t => mass μ*t) pu,congrArg (fun t => mass μ*t) pv]
  refine ⟨hp, le.trans s.1, fun hh => ?_⟩
  obtain ⟨em,eu',ev'⟩ := s.2 (hh.trans le)
  exact ⟨(ru eu').trans (congrArg box em), (rv ev').trans (congrArg box em)⟩

lemma objective_box {p : ℝ} (hp : 0 ≤ p) :
    objective (box p) (box p) p p = gamma*p^3 := by
  obtain ⟨hP,hI,hJ⟩ := box_moments hp
  have e : N p p = p * Real.sqrt 3 := by
    unfold N
    rw [show p^2+p*p+p^2 = p^2*3 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
  unfold objective B gamma
  rw [hP,hI,hJ,e]
  ring

/-- For measures of density at most one, the least upper endpoint of
interval domination is precisely the essential right endpoint. -/
def Endpoint (μ : Measure ℝ) (X : ℝ) := IsLeast {x | μ ≤ box x} X

lemma Endpoint.unique_box {p : ℝ} (hp : 0 < p) (h : Endpoint (box p) X) : X = p := by
  have m := mass_box hp.le
  exact le_antisymm (h.2 (show box p ≤ box p from le_rfl))
    (m.symm.trans_le (mass_le_cap h.1 (m.symm ▸ hp)))

theorem sharp_profile (h : Endpoint μ X) (k : Endpoint ν Y)
    (hm : 0 < mass μ) (hk : mass ν = mass μ) :
    let p := Real.sqrt (P μ + P ν)
    objective μ ν X Y ≤ gamma*p^3 ∧
    (objective μ ν X Y = gamma*p^3 ↔ μ = box p ∧ ν = box p) := by
  obtain ⟨hp,le,rigid⟩ := sharp_profile_cap h.1 k.1 hm hk
  refine ⟨le, fun eq => rigid eq.ge, fun ⟨a,b⟩ => ?_⟩
  have ex := Endpoint.unique_box hp (a ▸ h)
  have ey := Endpoint.unique_box hp (b ▸ k)
  exact (congrArg₂ (fun μ ν => objective μ ν X Y) a b).trans
    (by rw [ex,ey]; exact objective_box hp.le)

end Reuleaux
