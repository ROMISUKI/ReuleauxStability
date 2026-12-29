import Formalization.ReuleauxStability.BandWeights

/-! A uniform two-point approximation to the least mean angular
distance. The estimate is valid even when the smaller band changes
from one member of the family to the next. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

def InteriorNormal.weight (P : InteriorNormal) (s : ℝ) := E (band P.coord s)
def weightFloor (P Q : InteriorNormal) := min (wt P.coord) (wt Q.coord)

structure BandScale (P : InteriorNormal) (s : ℝ) : Prop where
  inside : Inside P.coord s
  lower : wt P.coord*s ≤ P.weight s
  upper : P.weight s ≤ 2*s

variable {P Q : InteriorNormal} {K : Body} {s t z : ℝ}

lemma weightFloor_pos (P Q : InteriorNormal) : 0 < weightFloor P Q :=
  lt_min (mul_pos S_pos (w_pos P.inside)) (mul_pos S_pos (w_pos Q.inside))

lemma InteriorNormal.weight_limit (P : InteriorNormal) :
    Tendsto (fun s => P.weight s/(2*s)) (𝓝[>] 0) (𝓝 (wt P.coord)) := by
  have h := (band_limit continuous_wt P.coord).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h.congr fun s => by rw [InteriorNormal.weight,E_integral,div_div,mul_comm s]

lemma band_scale (P : InteriorNormal) : ∀ᶠ s in 𝓝[>] (0:ℝ), BandScale P s := by
  have i : 0 < wt P.coord := mul_pos S_pos (w_pos P.inside)
  have j : wt P.coord < 1 := by
    have a : w P.coord < 1 := by unfold w; linarith [A_coarse P.coord]
    exact (mul_lt_mul_of_pos_left a S_pos).trans_le (by simpa using S_upper.le)
  filter_upwards [insertion_range P.inside,
    P.weight_limit.eventually (Ioo_mem_nhds (show wt P.coord/2 < wt P.coord by linarith) j)]
    with s h m
  obtain ⟨a,b,c,_⟩ := h
  have u : 0 < 2*s := by positivity
  exact ⟨⟨a,b,c⟩,by linarith only [(lt_div_iff₀ u).mp m.1],
    by linarith only [(div_lt_iff₀ u).mp m.2]⟩

lemma TwoInserted.weight_bounds (h : TwoInserted K P Q s t) (a : BandScale P s)
    (b : BandScale Q t) (l : 8*(s+t) < L) :
    S*sectorMass K ∈ Icc (P.weight s+Q.weight t) (P.weight s+Q.weight t+48*(s+t)^2) := by
  obtain ⟨μ,ν,ξ,i,j,k,m,e⟩ := h.tests a.inside b.inside l
  have q := e (fun _ => 1) continuous_const
  rw [sectorTest_one,sectorTest_one,← sectorMass] at q
  simp only [angleTest,one_mul,← E_integral] at q
  have u : 0 ≤ M μ ν ξ := add_nonneg (add_nonneg (W_nonneg i) (W_nonneg j)) (W_nonneg k)
  have r := mul_le_of_le_one_left u S_upper.le
  unfold InteriorNormal.weight
  exact ⟨by linarith only [q,mul_nonneg S_pos.le u],by linarith only [q,m,r]⟩

lemma BandScale.floor (a : BandScale P s) (b : BandScale Q t) :
    weightFloor P Q*s ≤ P.weight s ∧ weightFloor P Q*t ≤ Q.weight t :=
  ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) a.inside.pos.le).trans a.lower,
    (mul_le_mul_of_nonneg_right (min_le_right ..) b.inside.pos.le).trans b.lower⟩

lemma TwoInserted.size (h : TwoInserted K P Q s t) (a : BandScale P s) (b : BandScale Q t)
    (l : 8*(s+t) < L) :
    S*sectorMass K ∈ Icc (weightFloor P Q*(s+t)) (50*(s+t)) := by
  have m := h.weight_bounds a b l
  obtain ⟨i,j⟩ := a.floor b
  have r : s+t ≤ 1 := by linarith [L_small]
  have g := mul_le_mul_of_nonneg_right r (add_pos a.inside.pos b.inside.pos).le
  exact ⟨by linarith only [i,j,m.1],by linarith only [m.2,a.upper,b.upper,g]⟩

lemma TwoInserted.positive (h : TwoInserted K P Q s t) (a : BandScale P s) (b : BandScale Q t)
    (l : 8*(s+t) < L) : 0 < S*sectorMass K :=
  (mul_pos (weightFloor_pos P Q) (add_pos a.inside.pos b.inside.pos)).trans_le (h.size a b l).1

lemma TwoInserted.mean (h : TwoInserted K P Q s t) (a : BandScale P s) (b : BandScale Q t)
    (l : 8*(s+t) < L) (hz : z ∈ Icc 0 π) :
    |meanGap K z*(S*sectorMass K) -
      (angularGap z P.angle*P.weight s + angularGap z Q.angle*Q.weight t)| ≤ 194*(s+t)^2 := by
  obtain ⟨μ,ν,ξ,i,j,k,m,e⟩ := h.tests a.inside b.inside l
  have y := law_test h.1 (continuous_angularGap z).measurable (fun _ hx =>
    (abs_of_nonneg (angularGap_bounds hz hx).1).trans_le ((angularGap_bounds hz hx).2.trans pi_lt_four.le))
  rw [meanGap,y,div_mul_cancel₀ _ (h.positive a b l).ne',← sectorTest,e _ (continuous_angularGap z)]
  have u := sectorTest_gap i j k hz
  have m₀ : 0 ≤ M μ ν ξ := add_nonneg (add_nonneg (W_nonneg i) (W_nonneg j)) (W_nonneg k)
  have v := (mul_le_of_le_one_left m₀ S_upper.le).trans m
  obtain ⟨v₁,v₂⟩ := abs_le.mp (band_gap (P:=P) a.inside z)
  obtain ⟨w₁,w₂⟩ := abs_le.mp (band_gap (P:=Q) b.inside z)
  have f := mul_le_mul_of_nonneg_left a.upper a.inside.pos.le
  have g := mul_le_mul_of_nonneg_left b.upper b.inside.pos.le
  unfold InteriorNormal.weight at f g ⊢
  apply abs_le.mpr
  constructor <;> linarith only [u.1,u.2,v,v₁,v₂,w₁,w₂,f,g,
    mul_pos a.inside.pos b.inside.pos,sq_nonneg (s+t)]

private lemma gap_self (x : ℝ) : angularGap x x = 0 := by
  simp [angularGap,short,min_eq_left pi_pos.le]

theorem two_direction_estimate (h : TwoInserted K P Q s t) (a : BandScale P s)
    (b : BandScale Q t) (l : 8*(s+t) < L) :
    |dispersion K*(S*sectorMass K) -
      angularGap P.angle Q.angle * min (P.weight s) (Q.weight t)| ≤ 194*(s+t)^2 := by
  have p := Ioo_subset_Icc_self P.angle_mem
  have q := Ioo_subset_Icc_self Q.angle_mem
  obtain ⟨⟨z,hz,e⟩,m⟩ := angular_minimum h.1
  have i : 0 ≤ P.weight s := E_nn a.inside.cap
  have j : 0 ≤ Q.weight t := E_nn b.inside.cap
  apply abs_le.mpr
  constructor
  · have g := (abs_le.mp (h.mean a b l hz)).1
    rw [e] at g
    have r := mul_le_mul_of_nonneg_right (gap_triangle p q hz) (le_min i j)
    have u := mul_le_mul_of_nonneg_left (min_le_left (P.weight s) (Q.weight t))
      (angularGap_bounds hz p).1
    have v := mul_le_mul_of_nonneg_left (min_le_right (P.weight s) (Q.weight t))
      (angularGap_bounds hz q).1
    linarith only [r,u,v,g]
  have w := (h.positive a b l).le
  rcases min_choice (P.weight s) (Q.weight t) with r|r
  · have y := (abs_le.mp (h.mean a b l q)).2
    rw [gap_self,gap_symm Q.angle] at y
    rw [r]
    linarith only [y,mul_le_mul_of_nonneg_right (m ⟨_,q,rfl⟩) w]
  have y := (abs_le.mp (h.mean a b l p)).2
  rw [gap_self] at y
  rw [r]
  linarith only [y,mul_le_mul_of_nonneg_right (m ⟨_,p,rfl⟩) w]

end Reuleaux
