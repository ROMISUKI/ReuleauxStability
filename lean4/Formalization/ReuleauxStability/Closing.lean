import Formalization.ReuleauxStability.Midpoint
import Formalization.ReuleauxStability.Pentagon

/-! Closing an inserted band at any interior normal. Invert the two
near-end weights explicitly, then solve one scalar equation by the
intermediate value theorem. Only one of the two far shifts is used. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real Filter
open scoped Topology

def nearWeight (x : ℝ) := (cos (L-x)-1/2)/S
def farWeight (x : ℝ) := capHeight x/S
def stripLength (x : ℝ) := L-arccos (1/2+S*x)
def twoEnds (x y : ℝ) := box x + rightStrip y

@[fun_prop] lemma continuous_nearWeight : Continuous nearWeight := by unfold nearWeight; fun_prop
@[fun_prop] lemma continuous_farWeight : Continuous farWeight := by
  unfold farWeight capHeight; fun_prop
@[fun_prop] lemma continuous_stripLength : Continuous stripLength := by
  unfold stripLength; fun_prop

variable {x y z s p : ℝ}

lemma near_integral (q : 0 ≤ x) : (∫ t, a t ∂box x) = nearWeight x := by
  rw [integral_a q,nearWeight,cos_sub,cos_L,show sin L=S from rfl,kappa,capHeight]
  have := S_pos
  field_simp
  ring

@[simp] lemma far_zero : farWeight 0 = 0 := by simp [farWeight,capHeight]
@[simp] lemma near_zero : nearWeight 0 = 0 := by simp [nearWeight,cos_L]

lemma strip_inverse (h : x ∈ sector) : stripLength (nearWeight x) = x := by
  rw [stripLength,nearWeight,mul_div_cancel₀ _ S_pos.ne',add_sub_cancel,
    arccos_cos (flip_mem h).1 (by linarith [h.1,L_half_pi,pi_pos]),sub_sub_cancel]

lemma strip_mono : Monotone stripLength :=
  fun _ _ e => sub_le_sub_left (arccos_le_arccos (add_le_add_right
    (mul_le_mul_of_nonneg_left e S_pos.le) _)) _

lemma near_lower (h : x ∈ sector) (b : x ≤ 1/4) : x/2 ≤ nearWeight x := by
  rw [← near_integral h.1,box,← intervalIntegral.integral_of_le h.1]
  have e := intervalIntegral.integral_mono_on h.1 (intervalIntegrable_const (c:=(1:ℝ)/2))
    (continuous_a.intervalIntegrable (μ:=volume) _ _) (fun t ht => by
      linarith [(a_drop (show t ∈ sector from ⟨ht.1,ht.2.trans h.2⟩)).2,ht.2])
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at e
  linarith

lemma far_bounds (h : x ∈ sector) : 0 ≤ farWeight x ∧ farWeight x ≤ x^2 := by
  rw [farWeight]
  refine ⟨div_nonneg (capHeight_nonneg _) S_pos.le,(div_le_iff₀ S_pos).mpr ?_⟩
  linarith [(capHeight_bounds h).2,mul_le_mul_of_nonneg_left S_lower.le (sq_nonneg x),sq_nonneg x]

lemma strip_solution (h : x ∈ sector) (a : 0 < y) (b : y ≤ nearWeight x) :
    stripLength y ∈ Ioc 0 x ∧ nearWeight (stripLength y) = y := by
  have lo : 0 ≤ stripLength y := (strip_inverse zero_mem).symm.trans_le
    (strip_mono (by simpa using a.le))
  have hi := (strip_mono b).trans_eq (strip_inverse h)
  have e : nearWeight (stripLength y) = y := by
    rw [nearWeight,stripLength,sub_sub_cancel,cos_arccos
      (by linarith [mul_pos S_pos a]) (by
        rw [nearWeight,le_div_iff₀ S_pos] at b; linarith [cos_le_one (L-x)]),
      add_sub_cancel_left,mul_div_cancel_left₀ _ S_pos.ne']
  exact ⟨⟨lt_of_le_of_ne lo (by intro r; rw [← r,near_zero] at e; exact a.ne e),hi⟩,e⟩

def Shifts (X Y d u r j t : ℝ) :=
  u ∈ Ioc 0 d ∧ r ∈ Icc 0 d ∧ j ∈ Icc 0 d ∧ t ∈ Ioc 0 d ∧
  (r = 0 ∨ j = 0) ∧ Y = nearWeight u + farWeight r ∧
  farWeight u + nearWeight r = nearWeight j + farWeight t ∧
  X = farWeight j + nearWeight t

lemma shifts_exist {X Y d : ℝ} (h : d ∈ sector) (b : d ≤ 1/4)
    (i : X ∈ Ioc (d^2) (d/2)) (k : Y ∈ Ioc (d^2) (d/2)) :
    ∃ u r j t, Shifts X Y d u r j t := by
  let R := fun z : ℝ => max z 0
  let J := fun z : ℝ => max (-z) 0
  let U := fun z => stripLength (Y - farWeight (R z))
  let T := fun z => stripLength (X - farWeight (J z))
  let F := fun z => farWeight (U z) + nearWeight (R z) - (nearWeight (J z) + farWeight (T z))
  have c : Continuous F := by unfold F U T R J; fun_prop
  have sm : ∀ x ∈ Icc 0 d, 0 ≤ farWeight x ∧ farWeight x ≤ d^2 := by
    intro x hx
    have a := far_bounds (show x ∈ sector from ⟨hx.1,hx.2.trans h.2⟩)
    exact ⟨a.1,a.2.trans (pow_le_pow_left₀ hx.1 hx.2 2)⟩
  have sol : ∀ m ∈ Ioc (d^2) (d/2), ∀ x ∈ Icc 0 d,
      stripLength (m-farWeight x) ∈ Ioc 0 d ∧
        nearWeight (stripLength (m-farWeight x)) = m-farWeight x :=
    fun m hm x hx => strip_solution h (by linarith [hm.1,(sm x hx).2])
      (by linarith [hm.2,(sm x hx).1,near_lower h b])
  have r : ∀ z ∈ Icc (-d) d, R z ∈ Icc 0 d := fun _ hz =>
    ⟨le_max_right ..,max_le hz.2 h.1⟩
  have j : ∀ z ∈ Icc (-d) d, J z ∈ Icc 0 d := fun _ hz =>
    ⟨le_max_right ..,max_le (by linarith [hz.1]) h.1⟩
  have a : ∀ z ∈ Icc (-d) d, 0 ≤ farWeight (U z) ∧ farWeight (U z) ≤ d^2 :=
    fun z hz => sm _ (Ioc_subset_Icc_self (sol Y k _ (r z hz)).1)
  have e : ∀ z ∈ Icc (-d) d, 0 ≤ farWeight (T z) ∧ farWeight (T z) ≤ d^2 :=
    fun z hz => sm _ (Ioc_subset_Icc_self (sol X i _ (j z hz)).1)
  have l : -d ≤ d := by linarith [h.1]
  have q := near_lower h b
  have f : F (-d) ≤ 0 := by
    unfold F
    rw [show R (-d)=0 from max_eq_right (neg_nonpos.mpr h.1),
      show J (-d)=d by simp [J,max_eq_left h.1],near_zero]
    linarith [(a _ (left_mem_Icc.mpr l)).2,(e _ (left_mem_Icc.mpr l)).1,i.1,i.2]
  have g : 0 ≤ F d := by
    unfold F
    rw [show R d=d from max_eq_left h.1,
      show J d=0 from max_eq_right (neg_nonpos.mpr h.1),near_zero]
    linarith [(a _ (right_mem_Icc.mpr l)).1,(e _ (right_mem_Icc.mpr l)).2,i.1,i.2]
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc l c.continuousOn (show 0 ∈ Icc (F (-d)) (F d) from ⟨f,g⟩)
  have su := sol Y k _ (r z hz)
  have st := sol X i _ (j z hz)
  refine ⟨U z,R z,J z,T z,su.1,r z hz,j z hz,st.1,?_,?_,sub_eq_zero.mp eq,?_⟩
  · rcases le_total z 0 with w|w
    · exact Or.inl (max_eq_right w)
    · exact Or.inr (max_eq_right (neg_nonpos.mpr w))
  · unfold U; linarith [su.2]
  · unfold T; linarith [st.2]

lemma twoEnds_cap (hx : x ∈ sector) (hy : y ∈ sector) (l : x+y ≤ L) :
    twoEnds x y ≤ box L := by
  have dis : Disjoint (Ioc (0:ℝ) x) (Ioc (L-y) L) :=
    disjoint_left.mpr fun _ a b => by linarith [a.2,b.1]
  rw [twoEnds,rightStrip,box,← Measure.restrict_union dis measurableSet_Ioc]
  exact Measure.restrict_mono (union_subset (Ioc_subset_Ioc le_rfl hx.2)
    (Ioc_subset_Ioc (flip_mem hy).1 le_rfl)) le_rfl

lemma twoEnds_integrals (hx : x ∈ sector) (hy : y ∈ sector) :
    (∫ t, a t ∂twoEnds x y) = nearWeight x + farWeight y ∧
    (∫ t, b t ∂twoEnds x y) = farWeight x + nearWeight y ∧
    W (twoEnds x y) = W (box x)+W (box y) := by
  have g : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (box x) :=
    fun c => integrable_sector (box_cap hx) c
  have f : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (rightStrip y) :=
    fun c => integrable_sector (right_cap hy) c
  unfold twoEnds
  rw [integral_add_measure (g continuous_a) (f continuous_a),
    integral_add_measure (g continuous_b) (f continuous_b),near_integral hx.1,integral_b hx.1,
    right_integral hy.1,right_integral hy.1]
  simp only [a_flip,b_flip,near_integral hy.1,integral_b hy.1,farWeight,true_and]
  rw [W,integral_add_measure (g continuous_w) (f continuous_w),← W,← W,right_weight hy.1]

lemma insertion_range (hp : p ∈ innerSector) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ 0 < p-s ∧ p+s < L ∧ 8*s < L ∧ 4*s ≤ 1/4 ∧
    (∫ x, a x ∂band p s) ∈ Ioc ((4*s)^2) (4*s/2) ∧
    (∫ x, b x ∂band p s) ∈ Ioc ((4*s)^2) (4*s/2) := by
  have wp := w_pos hp
  unfold w A at wp
  have u := a_bounds (Ioo_subset_Icc_self hp)
  have v := b_bounds (Ioo_subset_Icc_self hp)
  have r : ∀ f : ℝ → ℝ, Continuous f → 0 < f p → (∀ x ∈ sector, f x ≤ 1) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), (∫ x, f x ∂band p s) ∈ Ioc ((4*s)^2) (4*s/2) := by
    intro f c a b
    filter_upwards [Ioo_mem_nhdsGT hp.1,Ioo_mem_nhdsGT (sub_pos.mpr hp.2),
      Ioo_mem_nhdsGT (show 0 < f p/16 by linarith),
      (band_limit c p).eventually (Ioi_mem_nhds (show f p < 2*f p by linarith))] with s hs ht ha h
    have pos := hs.1
    have le : p-s ≤ p+s := by linarith
    have m := intervalIntegral.integral_mono_on le (c.intervalIntegrable (μ:=volume) _ _)
      (intervalIntegrable_const (c:=(1:ℝ))) (fun x hx => b _ ⟨by linarith [hx.1,hs.2],
        by linarith [hx.2,ht.2]⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le le] at m
    have q := (lt_div_iff₀ pos).mp (show f p < (∫ x, f x ∂band p s)/s from h)
    exact ⟨by linarith [mul_lt_mul_of_pos_right ha.2 pos],by unfold band; linarith⟩
  filter_upwards [Ioo_mem_nhdsGT hp.1,Ioo_mem_nhdsGT (sub_pos.mpr hp.2),
    Ioo_mem_nhdsGT (show 0 < L/8 by linarith [L_pos]),
    Ioo_mem_nhdsGT (show (0:ℝ) < 1/16 by norm_num),
    r a continuous_a (by linarith [v.2]) (fun _ h => (a_bounds h).2),
    r b continuous_b (by linarith [u.2]) (fun _ h => (b_bounds h).2)] with s i j k l m n
  exact ⟨i.1,by linarith [i.2],by linarith [j.2],by linarith [k.2],by linarith [l.2],m,n⟩

end Reuleaux
