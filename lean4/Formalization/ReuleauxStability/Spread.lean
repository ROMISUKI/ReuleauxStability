import Formalization.ReuleauxStability.Slope

/-! §3. The probability integral on the unoriented normal circle.
We store unnormalized weights multiplied by S. Each of three charts
uses the candidate centre in its first sector. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter

def wt (x : ℝ) := S*w x
def E (μ : Measure ℝ) := S*W μ
def total (μ ν ξ : Measure ℝ) := E μ + E ν + E ξ
def dev (μ : Measure ℝ) (z : ℝ) := ∫ x, |z-x| * wt x ∂μ
def short (x : ℝ) := min x (π-x)
def across (μ : Measure ℝ) (z : ℝ) := ∫ x, short (z+x)*wt x ∂μ
def back (μ : Measure ℝ) (z : ℝ) := ∫ x, short (z+(L-x))*wt x ∂μ
def cost (μ ν ξ : Measure ℝ) (z : ℝ) := dev μ z + across ν (L-z) + back ξ z
def walk (μ ν ξ : Measure ℝ) (z : ℝ) :=
  dev μ z + ((L-z)*E ν + dev ν 0) + (z*E ξ + dev ξ L)
def chartMin (μ ν ξ : Measure ℝ) := sInf (cost μ ν ξ '' sector)
def leastCost (μ ν ξ : Measure ℝ) :=
  min (chartMin μ ν ξ) (min (chartMin ν ξ μ) (chartMin ξ μ ν))
def spread (μ ν ξ : Measure ℝ) := leastCost μ ν ξ / total μ ν ξ

variable {μ ν ξ : Measure ℝ} {x y z : ℝ}

@[fun_prop] lemma continuous_wt : Continuous wt := by unfold wt; fun_prop
@[fun_prop] lemma continuous_short : Continuous short := by unfold short; fun_prop
lemma wt_nn (hx : x ∈ sector) : 0 ≤ wt x := mul_nonneg S_pos.le (w_nonneg hx)
lemma E_nn (h : μ ≤ box L) : 0 ≤ E μ := mul_nonneg S_pos.le (W_nonneg h)
lemma E_integral (μ : Measure ℝ) : E μ = ∫ x, wt x ∂μ := (integral_const_mul _ _).symm
lemma total_eq (μ ν ξ : Measure ℝ) : total μ ν ξ = S*M μ ν ξ := by
  unfold total E M; ring
lemma total_rotate (μ ν ξ : Measure ℝ) : total ν ξ μ = total μ ν ξ := by unfold total; ring
lemma least_rotate (μ ν ξ : Measure ℝ) : leastCost ν ξ μ = leastCost μ ν ξ := by
  unfold leastCost; rw [← min_assoc,min_comm _ (chartMin μ ν ξ)]

lemma dev_nn (h : μ ≤ box L) (z : ℝ) : 0 ≤ dev μ z :=
  integral_nonneg_of_ae ((ae_sector h).mono fun _ hx => mul_nonneg (abs_nonneg _) (wt_nn hx))

lemma sector_span (hx : x ∈ sector) (hy : y ∈ sector) : |x-y| ≤ L :=
  abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

lemma dev_le (h : μ ≤ box L) (hz : z ∈ sector) : dev μ z ≤ 2*E μ := by
  rw [dev,E_integral,← integral_const_mul]
  apply integral_mono_ae (integrable_sector h (by fun_prop)) (integrable_sector h (by fun_prop))
  exact (ae_sector h).mono fun _ hx => mul_le_mul_of_nonneg_right
    ((sector_span hz hx).trans (by linarith [L_small])) (wt_nn hx)

lemma dev_triangle (h : μ ≤ box L) (y z : ℝ) :
    dev μ y ≤ |y-z| * E μ+dev μ z ∧ |y-z| * E μ ≤ dev μ y+dev μ z := by
  have i := integrable_sector h continuous_wt
  have j : ∀ u : ℝ, Integrable (fun x => |u-x| * wt x) μ := fun _ => integrable_sector h (by fun_prop)
  rw [dev,dev,E_integral,← integral_const_mul,← integral_add (i.const_mul _) (j z),
    ← integral_add (j y) (j z)]
  constructor
  · apply integral_mono_ae (j y) ((i.const_mul _).add (j z))
    filter_upwards [ae_sector h] with x hx
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le ..) (wt_nn hx)
  · apply integral_mono_ae (i.const_mul _) ((j y).add (j z))
    filter_upwards [ae_sector h] with x hx
    rw [Pi.add_apply,← add_mul,abs_sub_comm z x]
    exact mul_le_mul_of_nonneg_right (abs_sub_le ..) (wt_nn hx)

lemma short_bounds (hx : x ∈ sector) (hz : z ∈ sector) :
    (z+x)/2 ≤ short (z+x) ∧ short (z+x) ≤ z+x := by
  have q : π = 3*L := by unfold L; ring
  exact ⟨le_min (by linarith [hx.1,hz.1]) (by linarith [hx.2,hz.2]),min_le_left ..⟩

lemma weighted_short (h : μ ≤ box L) (hz : z ∈ sector) {y : ℝ} (hy : y ∈ sector)
    (f : ℝ → ℝ) (c : Continuous f) (e : ∀ x ∈ sector, f x = |y-x|) :
    let u := ∫ x, short (z+f x)*wt x ∂μ
    u ≤ z*E μ + dev μ y ∧ z*E μ + dev μ y ≤ 2*u := by
  have a : Integrable (fun x => short (z+f x)*wt x) μ := integrable_sector h (by fun_prop)
  have b : Integrable (fun x => z*wt x) μ := integrable_sector h (by fun_prop)
  have d : Integrable (fun x => |y-x| * wt x) μ := integrable_sector h (by fun_prop)
  dsimp only
  rw [E_integral,dev,← integral_const_mul,← integral_add b d,← integral_const_mul]
  have w : ∀ x ∈ sector, (z+|y-x|)/2 ≤ short (z+f x) ∧ short (z+f x) ≤ z+|y-x| := by
    intro x hx
    rw [e x hx]
    exact short_bounds ⟨abs_nonneg _,sector_span hy hx⟩ hz
  constructor
  · apply integral_mono_ae a (b.add d)
    filter_upwards [ae_sector h] with x hx
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (w x hx).2 (wt_nn hx)
  · apply integral_mono_ae (b.add d) (a.const_mul _)
    filter_upwards [ae_sector h] with x hx
    rw [Pi.add_apply,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(w x hx).1]) (wt_nn hx)

lemma cost_walk (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) (hz : z ∈ sector) :
    cost μ ν ξ z ≤ walk μ ν ξ z ∧ walk μ ν ξ z ≤ 2*cost μ ν ξ z := by
  have a : across ν (L-z) ≤ (L-z)*E ν+dev ν 0 ∧ (L-z)*E ν+dev ν 0 ≤ 2*across ν (L-z) :=
    weighted_short k (flip_mem hz) zero_mem id continuous_id
      (fun x hx => by simp [abs_of_nonneg hx.1])
  have b : back ξ z ≤ z*E ξ+dev ξ L ∧ z*E ξ+dev ξ L ≤ 2*back ξ z :=
    weighted_short l hz L_mem (fun x => L-x) (by fun_prop)
      (fun _ hx => (abs_of_nonneg (sub_nonneg.mpr hx.2)).symm)
  unfold cost walk
  constructor <;> linarith [a.1,a.2,b.1,b.2,dev_nn h z]

lemma walk_nn (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) (hz : z ∈ sector) :
    0 ≤ walk μ ν ξ z :=
  add_nonneg (add_nonneg (dev_nn h z) (add_nonneg
    (mul_nonneg (flip_mem hz).1 (E_nn k)) (dev_nn k _)))
      (add_nonneg (mul_nonneg hz.1 (E_nn l)) (dev_nn l _))

lemma continuous_moment (h : μ ≤ box L) {f : ℝ → ℝ → ℝ}
    (c : ∀ z, Continuous (f z)) (d : ∀ x, Continuous (fun z => f z x))
    (e : ∀ z ∈ sector, ∀ x ∈ sector, |f z x| ≤ 2) :
    ContinuousOn (fun z => ∫ x, f z x*wt x ∂μ) sector := by
  apply continuousOn_of_dominated (bound:=fun x => 2*wt x)
  · exact fun z _ => ((c z).mul continuous_wt).aestronglyMeasurable
  · intro z hz
    filter_upwards [ae_sector h] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nn hx)]
    exact mul_le_mul_of_nonneg_right (e _ hz _ hx) (wt_nn hx)
  · exact integrable_sector h (by fun_prop)
  · exact ae_of_all _ fun x => ((d x).mul continuous_const).continuousOn

lemma dev_cont (h : μ ≤ box L) : ContinuousOn (dev μ) sector :=
  continuous_moment (f:=fun z x => |z-x|) h (by intros; fun_prop) (by intros; fun_prop)
    fun _ hz _ hx => by rw [abs_abs]; linarith [sector_span hz hx,L_small]

lemma cost_cont (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    ContinuousOn (cost μ ν ξ) sector := by
  have b : ∀ x ∈ sector, ∀ y ∈ sector, |short (x+y)| ≤ 2 := by
    intro x hx y hy
    have a := short_bounds hy hx
    have q : π = 3*L := by unfold L; ring
    have u : short (x+y) ≤ π-(x+y) := min_le_right ..
    exact abs_le.mpr ⟨by linarith [a.1,hx.1,hy.1],by linarith [a.2,L_small]⟩
  exact ((dev_cont h).add (continuous_moment (f:=fun z x => short (L-z+x)) k
    (by intros; fun_prop) (by intros; fun_prop) fun _ hz _ hx => b _ (flip_mem hz) _ hx)).add
    (continuous_moment (f:=fun z x => short (z+(L-x))) l
      (by intros; fun_prop) (by intros; fun_prop) fun _ hz _ hx => b _ hz _ (flip_mem hx))

lemma chart_min (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    ∃ z ∈ sector, cost μ ν ξ z = chartMin μ ν ξ ∧
      ∀ x ∈ sector, chartMin μ ν ξ ≤ cost μ ν ξ x := by
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMinOn ⟨_,zero_mem⟩ (cost_cont h k l)
  have e : cost μ ν ξ z = chartMin μ ν ξ := (IsLeast.csInf_eq (s:=cost μ ν ξ '' sector)
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact m hx⟩).symm
  exact ⟨z,hz,e,fun _ hx => e.symm.trans_le (m hx)⟩

lemma least_nn (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L) :
    0 ≤ leastCost μ ν ξ := by
  have nn : ∀ {μ ν ξ}, μ ≤ box L → ν ≤ box L → ξ ≤ box L → 0 ≤ chartMin μ ν ξ := by
    intro μ ν ξ a b c
    obtain ⟨z,hz,e,_⟩ := chart_min a b c
    linarith [(cost_walk a b c hz).2,walk_nn a b c hz]
  exact le_min (nn h k l) (le_min (nn k l h) (nn l h k))

end Reuleaux
