import Formalization.ReuleauxStability.Arcs
import Formalization.ReuleauxStability.SharpFamily

/-! §6. Verification of the five circular arcs of the sharp example
in normal coordinates. The other half-turn follows by `Trace.opposite`. -/
noncomputable section
namespace Reuleaux
open Real Set Filter
open scoped Topology

lemma H_basis {x : ℝ} (hx : x ∈ sector) : H x = 1-(cos x+kappa*sin x)/2 := by
  rw [H_weight hx,A,a_formula,b,kappa]; ring

lemma b_formula (x : ℝ) : b x = 2*kappa*sin x := by rw [b,kappa]; ring

variable {s x : ℝ}

lemma split_first (hs : s ∈ sector) (hx : x ∈ sector) :
    angular (splitBody s) x = H x + v (box s) x := by
  rw [(split_data hs).2.2.1 hx,f₀]; ring

lemma split_middle (hs : s ∈ sector) (hx : x ∈ sector) :
    angular (splitBody s) (L+x) = 1-H x-v (box (compensate s)) x-v (box (compensate s)) (L-x) := by
  have e := (split_data hs).2.2.2.1 hx
  rw [ends_value (comp_mem hs),f₁,add_comm L x,H_shift] at e
  rw [add_comm]; linarith

lemma split_last (hs : s ∈ sector) (hx : x ∈ sector) :
    angular (splitBody s) (2*L+x) = H x + v (box s) (L-x) := by
  have e := (split_data hs).2.2.2.2 hx
  rw [right_value hs.1,f₂,add_comm (2*L) x,H_period x] at e
  rw [add_comm]; linarith

lemma comp_strict (hs : s ∈ innerSector) : 0 < compensate s ∧ compensate s < L/2 := by
  have h := Ioo_subset_Icc_self hs
  constructor
  · apply lt_of_le_of_ne (comp_mem h).1
    intro e
    have m := (compensation h).2
    rw [← e] at m
    have p : 0 < capHeight s/S := div_pos
      ((by nlinarith [hs.1] : 0 < s^2/4).trans_le (capHeight_bounds h).1) S_pos
    simp [box] at m
    linarith
  · have q := cos_lt_cos_of_nonneg_of_le_pi hs.1.le (by linarith [L_half_pi,pi_pos]) hs.2
    rw [cos_L] at q
    unfold compensate
    linarith [arcsin_lt_zero.mpr (sub_neg.mpr q)]

lemma split_initial_pair (hs : s ∈ innerSector) :
    Trace (splitBody s) 0 s 0 ∧ Trace (splitBody s) s L 1 := by
  have h := Ioo_subset_Icc_self hs
  have w := split_width s
  have i : Trace (splitBody s) (0+0) (0+s) 0 := by
    apply trace_formula w _ hs.1
    refine ⟨1/2,-kappa/2+sin s-kappa*capHeight s,fun x hx => ?_⟩
    have m : x ∈ sector := ⟨hx.1,hx.2.trans h.2⟩
    rw [zero_add,split_first h m,H_basis m,box_before h m hx.2,
      show capHeight x=1-cos x from rfl]
    ring
  have j : Trace (splitBody s) (0+s) (0+L) 1 := by
    apply trace_formula w _ hs.2
    refine ⟨-1/2+capHeight s,-kappa/2-kappa*capHeight s,fun x hx => ?_⟩
    have m : x ∈ sector := ⟨h.1.trans hx.1,hx.2⟩
    rw [zero_add,split_first h m,H_basis m,box_after h hx.1,a_formula]
    ring
  simpa only [zero_add] using And.intro i j

lemma split_middle_three (hs : s ∈ innerSector) :
    let b := compensate s
    Trace (splitBody s) L (L+b) 1 ∧ Trace (splitBody s) (L+b) (2*L-b) 0 ∧
    Trace (splitBody s) (2*L-b) (2*L) 1 := by
  have h := Ioo_subset_Icc_self hs
  have w := split_width s
  have c := comp_mem h
  let d := compensate s
  have q : 0 < d ∧ d < L/2 := comp_strict hs
  have i : Trace (splitBody s) (L+0) (L+d) 1 := by
    apply trace_formula w _ q.1
    refine ⟨-1/2,kappa/2-sin d-kappa*capHeight d,fun x hx => ?_⟩
    have m : x ∈ sector := ⟨hx.1,hx.2.trans c.2⟩
    have r : d ≤ L-x := by linarith [q.2,hx.2]
    rw [split_middle h m,H_basis m,box_before c m hx.2,box_after c r,
      a_flip,b_formula,show capHeight x=1-cos x from rfl]
    unfold d; ring
  have j : Trace (splitBody s) (L+d) (L+(L-d)) 0 := by
    apply trace_formula w _ (by linarith [q.2])
    refine ⟨1/2-capHeight d,kappa/2-kappa*capHeight d,fun x hx => ?_⟩
    have m : x ∈ sector := ⟨c.1.trans hx.1,by linarith [hx.2,q.1]⟩
    have r : d ≤ L-x := by linarith [hx.2]
    rw [split_middle h m,H_basis m,box_after c hx.1,box_after c r,a_flip,b_formula,a_formula]
    unfold d; ring
  have k : Trace (splitBody s) (L+(L-d)) (L+L) 1 := by
    apply trace_formula w _ (by linarith [q.1])
    refine ⟨1/2-capHeight d-cos (L-d),kappa/2-kappa*capHeight d-sin (L-d),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨by linarith [hx.1,q.2,L_pos],hx.2⟩
    have r : L-x ≤ d := by linarith [hx.1]
    have u : d ≤ x := by linarith [q.2,hx.1]
    rw [split_middle h m,H_basis m,box_after c u,box_before' c (flip_mem m) r,
      a_flip,b_formula,a_formula,show compensate s-(L-x)=x-(L-d) by unfold d; ring,
      show capHeight (x-(L-d))=1-cos (x-(L-d)) from rfl,cos_sub]
    unfold d; ring
  rw [add_zero] at i
  rw [show L+(L-d)=2*L-d by ring] at j k
  rw [← two_mul] at k
  exact ⟨i,j,k⟩

lemma split_final_pair (hs : s ∈ innerSector) :
    Trace (splitBody s) (2*L) (π-s) 1 ∧ Trace (splitBody s) (π-s) π 0 := by
  have h := Ioo_subset_Icc_self hs
  have w := split_width s
  have i : Trace (splitBody s) (2*L+0) (2*L+(L-s)) 1 := by
    apply trace_formula w _ (sub_pos.mpr hs.2)
    refine ⟨-1/2,-kappa/2+2*kappa*capHeight s,fun x hx => ?_⟩
    have m : x ∈ sector := ⟨hx.1,hx.2.trans (flip_mem h).2⟩
    rw [split_last h m,H_basis m,box_after h (show s ≤ L-x by linarith [hx.2]),a_flip,b_formula]
    ring
  have j : Trace (splitBody s) (2*L+(L-s)) (2*L+L) 0 := by
    apply trace_formula w _ (sub_lt_self _ hs.1)
    refine ⟨-1/2+cos (L-s),-kappa/2+2*kappa*capHeight s+sin (L-s),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨(flip_mem h).1.trans hx.1,hx.2⟩
    rw [split_last h m,H_basis m,box_before' h (flip_mem m) (by linarith [hx.1]),
      a_flip,b_formula,show s-(L-x)=x-(L-s) by ring,
      show capHeight (x-(L-s))=1-cos (x-(L-s)) from rfl,cos_sub]
    ring
  rw [show 2*L+(L-s)=π-s by unfold L; ring] at i j
  rw [add_zero] at i
  rw [show 2*L+L=π by unfold L; ring] at j
  exact ⟨i,j⟩

theorem split_arcs (hs : s ∈ innerSector) :
    let b := compensate s
    Trace (splitBody s) 0 s 0 ∧ Trace (splitBody s) s (L+b) 1 ∧
    Trace (splitBody s) (L+b) (2*L-b) 0 ∧ Trace (splitBody s) (2*L-b) (π-s) 1 ∧
    Trace (splitBody s) (π-s) π 0 := by
  obtain ⟨a,b⟩ := split_initial_pair hs
  obtain ⟨c,d,e⟩ := split_middle_three hs
  obtain ⟨f,g⟩ := split_final_pair hs
  have p := (comp_strict hs).1
  have l : π = 3*L := by unfold L; ring
  exact ⟨a,b.join c hs.2.le (by linarith),d,e.join f (by linarith) (by linarith [hs.2]),g⟩

theorem split_pentagon (hs : s ∈ innerSector) : ReuleauxPentagon (splitBody s) := by
  have q := comp_strict hs
  have l : π = 3*L := by unfold L; ring
  refine ⟨split_width s,0,s,L+compensate s,2*L-compensate s,π-s,hs.1,
    by linarith [hs.2,q.1],by linarith [q.2],by linarith [hs.2,q.1],by linarith [hs.1],?_⟩
  rw [zero_add]
  exact split_arcs hs

theorem sharp_pentagons :
    (∀ᶠ t in 𝓝[>] (0:ℝ), ReuleauxPentagon (competitor t) ∧ d (competitor t) = t) ∧
    Tendsto (fun t => (leading*t-excess (competitor t))/√t^3) (𝓝[>] 0) (𝓝 beta) := by
  refine ⟨?_,sharp_competitor.2.2⟩
  filter_upwards [parameter_limit.eventually (Ioo_mem_nhdsGT L_pos),parameter_spec] with t h e
  exact ⟨split_pentagon h,e.2⟩

end Reuleaux
