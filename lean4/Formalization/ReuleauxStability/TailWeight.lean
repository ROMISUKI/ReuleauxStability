import Formalization.ReuleauxStability.StripComparison

/-! The omitted weight at the first switch. For radii below L the two
incident sectors are read in opposite directions. The third sector
lies entirely outside the ball. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

def incident (K : Body) := rev (μ₂ K)
def tailWeight (K : Body) (t : ℝ) :=
  W (outside (μ₀ K) t) + W (outside (incident K) t) + W (μ₁ K)
def tailFraction (K : Body) (t : ℝ) := tailWeight K t / sectorMass K
def gap (K : Body) := S*sectorMass K-linearDist K

variable {A : Body} {μ : Measure ℝ} {x s t : ℝ}

lemma incident_cap (h : UnitWidth A) : incident A ≤ box L := rev_cap (h.rotate _).defect_cap

lemma tail_split (h : UnitWidth A) (t : ℝ) :
    W (core (μ₀ A) t)+W (core (incident A) t)+tailWeight A t = sectorMass A := by
  have e : W (incident A) = W (μ₂ A) := rev_W _
  unfold tailWeight sectorMass M
  linarith only [e,core_add (μ:=μ₀ A) h.defect_cap t,core_add (incident_cap h) t]

lemma outside_cap (h : μ ≤ box L) (s : ℝ) : outside μ s ≤ box L :=
  Measure.restrict_le_self.trans h

lemma outside_nn (h : μ ≤ box L) (s : ℝ) : 0 ≤ W (outside μ s) := W_nonneg (outside_cap h s)
lemma tail_nn (h : UnitWidth A) (s : ℝ) : 0 ≤ tailWeight A s :=
  add_nonneg (add_nonneg (outside_nn h.defect_cap s) (outside_nn (incident_cap h) s))
    (W_nonneg (h.rotate _).defect_cap)

lemma outside_anti (h : μ ≤ box L) (b : s ≤ t) : W (outside μ t) ≤ W (outside μ s) := by
  have i := outside_cap h s
  have a : outside μ t ≤ outside μ s :=
    Measure.restrict_mono (compl_subset_compl.mpr (Iic_subset_Iic.mpr b)) le_rfl
  exact integral_mono_measure a ((ae_sector i).mono fun _ y => w_nonneg y) (integrable_sector i continuous_w)

lemma tail_anti (h : UnitWidth A) : Antitone (tailWeight A) :=
  fun _ _ b => add_le_add_left (add_le_add (outside_anti h.defect_cap b)
    (outside_anti (incident_cap h) b)) _

lemma layer_total (h : UnitWidth A) : S*sectorMass A = layerScale A^2/2 := by
  rw [layer_sq h]; ring

lemma loss_eq (A : Body) (h : UnitWidth A) :
    loss A = interaction (μ₀ A)+interaction (incident A)+interaction (μ₁ A) := by
  rw [loss,Q,incident,rev_interaction (μ:=μ₂ A) (h.rotate _).defect_cap]
  ring

lemma layer_loss_upper (h : UnitWidth A) (e : s = layerScale A) (p : s ∈ halfSector) :
    loss A ≤ 2*s^3/3+32*s*tailWeight A s := by
  have i : μ₀ A ≤ box L := h.defect_cap
  have j : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have k := incident_cap h
  have l : W (μ₀ A)+W (incident A)+W (μ₁ A) ≤ s^2 := by
    rw [incident,rev_W,add_right_comm,← M,← sectorMass,layer_mass h,← e]
    exact mul_le_of_le_one_left (sq_nonneg _) kappa_le
  have a := W_nonneg i
  have b := W_nonneg j
  have c := W_nonneg k
  have v := interaction_bound j (by linarith : W (μ₁ A) ≤ s^2)
  rw [sqrt_sq p.1] at v
  rw [loss_eq A h,tailWeight]
  linarith only [interaction_upper i p (by linarith),interaction_upper k p (by linarith),
    v,mul_nonneg p.1 b]

lemma gap_nn_body (h : UnitWidth A) (n : Nodes A) : 0 ≤ gap A :=
  sub_nonneg.mpr (actual_linear_bound h n)

lemma gain_eq (h : UnitWidth A) (n : Nodes A) :
    linearGain A = (loss A-leading*gap A)/layerScale A^3 := by
  rw [linearGain,gap,(matched_slope h n).2.1,mul_sub,← mul_assoc,leading_mul]
  ring

lemma core_pairs (h : UnitWidth A) (n : Nodes A) (p : t ∈ halfSector) :
    let H := height (core (μ₀ A) t)+height (core (incident A) t)
    leading*gap A ≤ (t*(1+kappa)+t^2)*sectorMass A+tailWeight A t-H+t^4 := by
  have i : μ₀ A ≤ box L := h.defect_cap
  have j : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have k : μ₂ A ≤ box L := (h.rotate _).defect_cap
  have u := half_sector p
  have f := common_depth (green_fit i j k) (v_nonneg j half_mem) u
  rw [← actual_D h n,← rev_v,← incident] at f
  have b := core_v i u
  have c := core_v (incident_cap h) u
  have y := mul_le_mul_of_nonneg_left ((add_le_add b c).trans f) leading_pos.le
  let H := height (core (μ₀ A) t)+height (core (incident A) t)
  have z : a t*(sectorMass A-tailWeight A t+H) ≤ (1+sin t)*(leading*linearDist A) := by
    have q := tail_split h t
    rw [← q,add_sub_cancel_right]
    unfold H
    linarith only [y,congrArg (fun x => x*a t*(W (core (μ₀ A) t)+
      W (core (incident A) t)+height (core (μ₀ A) t)+height (core (incident A) t))) leading_mul]
  have l : 1-a t ≤ t*kappa+t^2 := by
    rw [a_formula]
    have w := (capHeight_bounds u).2
    unfold capHeight at w
    linarith only [w,sq_nonneg t,mul_le_mul_of_nonneg_left (sin_le p.1) kappa_pos.le]
  have o : H ≤ t^3/3 := by
    unfold H
    linarith only [height_upper (μ:=core (μ₀ A) t) (cap_restrict i t) p,
      height_upper (μ:=core (incident A) t) (cap_restrict (incident_cap h) t) p]
  have r := mul_le_mul_of_nonneg_left o (sub_nonneg.mpr (a_bounds u).2)
  have m := (matched_slope h n).1
  have v := mul_nonneg (sub_nonneg.mpr (a_bounds u).2) (tail_nn h t)
  change leading*gap A ≤ _ + tailWeight A t-H+t^4
  rw [gap,mul_sub,← mul_assoc,leading_mul]
  linarith only [z,r,v,mul_le_mul_of_nonneg_right l (sectorMass_nonneg h),
    mul_le_mul_of_nonneg_left m (sin_nonneg u),mul_le_mul_of_nonneg_right (sin_le p.1)
      (sectorMass_nonneg h),mul_le_mul_of_nonneg_right (a_drop u).2 (pow_nonneg p.1 3),
    pow_nonneg p.1 4]

lemma tail_test (h : UnitWidth A) (n : Nodes A) (p : t ∈ halfSector) :
    t^3-(t*(1+kappa)+t^2)*sectorMass A-5*t^4-
      42*t*(kappa*t^2-sectorMass A+tailWeight A t)-tailWeight A t ≤ loss A-leading*gap A := by
  have i : μ₀ A ≤ box L := h.defect_cap
  have j : μ₁ A ≤ box L := (h.rotate _).defect_cap
  have k := incident_cap h
  have a := missing_weight (μ:=core (μ₀ A) t) (cap_restrict i t) p
  have b := missing_weight (μ:=core (incident A) t) (cap_restrict k t) p
  have u : core (μ₀ A) t ≤ μ₀ A := Measure.restrict_le_self
  have v : core (incident A) t ≤ incident A := Measure.restrict_le_self
  have l := core_pairs h n p
  dsimp only at l
  rw [loss_eq A h]
  linarith only [a.1,a.2,b.1,b.2,interaction_mono u i,interaction_mono v k,interaction_nonneg j,
    l,congrArg (fun x => t*x) (tail_split h t),mul_le_mul_of_nonneg_left (box_cost p).2 p.1]

end Reuleaux
