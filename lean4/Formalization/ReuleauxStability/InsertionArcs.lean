import Formalization.ReuleauxStability.Closing

/-! The switch pattern of an inserted interval with three shifted nodes. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real

variable {K : Body} {u v' r j t p s x z : ℝ}

lemma trace_closed (h : UnitWidth K) (le : u ≤ v')
    (e : ∃ a b : ℝ, ∀ x ∈ Icc u v', angular K (z+x) = a*cos x+b*sin x+r) :
    Trace K (z+u) (z+v') r := by
  rcases le.eq_or_lt with q|q
  · subst v'
    refine ⟨tracePoint K (z+u) - r • normal (z+u),fun x hx => ?_⟩
    rw [le_antisymm hx.2 hx.1,sub_add_cancel]
  exact trace_formula h z q e

lemma inserted_value (a : p-s ∈ sector) (b : p+s ∈ sector) (q : 0 ≤ s) (x : ℝ) :
    v (band p s) x = v (box (p+s)) x-v (box (p-s)) x := by
  have c : Continuous (G x) := by unfold G; fun_prop
  rw [v,v,v,band,box,box,← intervalIntegral.integral_of_le a.1,
    ← intervalIntegral.integral_of_le b.1,
    ← intervalIntegral.integral_of_le (by linarith : p-s ≤ p+s),
    eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]

lemma band_trace (h : UnitWidth K) (a : p-s ∈ sector) (b : p+s ∈ sector) (q : 0 < s)
    (e : EqOn (v (band p s)) (f₀ K) sector) :
    Trace K 0 (p-s) 1 ∧ Trace K (p-s) (p+s) 0 ∧ Trace K (p+s) L 1 := by
  have f : ∀ x ∈ sector, angular K (0+x) = H x + v (box (p+s)) x - v (box (p-s)) x := by
    intro x hx
    rw [zero_add,add_sub_assoc,← inserted_value a b q.le,e hx,f₀]
    ring
  have i : Trace K (0+0) (0+(p-s)) 1 := by
    apply trace_closed h a.1
    refine ⟨-1/2,-kappa/2+nearWeight (p+s)-nearWeight (p-s),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨hx.1,hx.2.trans a.2⟩
    rw [f x m,H_basis m,box_before b m (by linarith [hx.2]),box_before a m hx.2,
      ← near_integral a.1,← near_integral b.1,integral_a a.1,integral_a b.1]
    ring
  have y : Trace K (0+(p-s)) (0+(p+s)) 0 := by
    apply trace_closed h (by linarith)
    refine ⟨1/2-capHeight (p-s),-kappa/2+nearWeight (p+s)+kappa*capHeight (p-s),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨a.1.trans hx.1,hx.2.trans b.2⟩
    rw [f x m,H_basis m,box_before b m hx.2,box_after a hx.1,a_formula,
      ← near_integral b.1,integral_a b.1,show capHeight x = 1-cos x from rfl]
    ring
  have k : Trace K (0+(p+s)) (0+L) 1 := by
    apply trace_closed h b.2
    refine ⟨-1/2+capHeight (p+s)-capHeight (p-s),
      -kappa/2-kappa*capHeight (p+s)+kappa*capHeight (p-s),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨b.1.trans hx.1,hx.2⟩
    rw [f x m,H_basis m,box_after b hx.1,box_after a (by linarith [hx.1]),a_formula]
    ring
  simpa only [zero_add] using And.intro i (And.intro y k)

lemma twoEnds_value (a : u ∈ sector) (b : r ∈ sector) (x : ℝ) :
    v (twoEnds u r) x = v (box u) x+v (box r) (L-x) := by
  have c : Continuous (G x) := by unfold G; fun_prop
  rw [← right_value b.1,v,twoEnds,integral_add_measure (integrable_sector (box_cap a) c)
    (integrable_sector (right_cap b) c)]
  rfl

lemma ends_trace (h : UnitWidth K) (a : u ∈ sector) (b : r ∈ sector) (c : u+r ≤ L)
    {d : ℝ} (e : ∀ x ∈ sector, angular K (z+x) = d + (1-2*d)*(H x+v (twoEnds u r) x)) :
    Trace K z (z+u) d ∧ Trace K (z+u) (z+(L-r)) (1-d) ∧ Trace K (z+(L-r)) (z+L) d := by
  have i : Trace K (z+0) (z+u) d := by
    apply trace_closed h a.1
    refine ⟨(1-2*d)/2,(1-2*d)*(-kappa/2+nearWeight u+2*kappa*capHeight r),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨hx.1,hx.2.trans a.2⟩
    rw [e x m,H_basis m,twoEnds_value a b,box_before a m hx.2,
      box_after b (by linarith [hx.2]),a_flip,b_formula,← near_integral a.1,integral_a a.1,
      show capHeight x = 1-cos x from rfl]
    ring
  rw [add_zero] at i
  refine ⟨i,?_,?_⟩
  · apply trace_closed h (by linarith)
    refine ⟨(1-2*d)*(-1/2+capHeight u),(1-2*d)*(-kappa/2-kappa*capHeight u+2*kappa*capHeight r),
      fun x hx => ?_⟩
    have m : x ∈ sector := ⟨a.1.trans hx.1,hx.2.trans (flip_mem b).2⟩
    rw [e x m,H_basis m,twoEnds_value a b,box_after a hx.1,
      box_after b (by linarith [hx.2]),a_flip,b_formula,a_formula]
    ring
  · apply trace_closed h (flip_mem b).2
    refine ⟨(1-2*d)*(-1/2+capHeight u+cos (L-r)),
      (1-2*d)*(-kappa/2-kappa*capHeight u+2*kappa*capHeight r+sin (L-r)),fun x hx => ?_⟩
    have m : x ∈ sector := ⟨(flip_mem b).1.trans hx.1,hx.2⟩
    rw [e x m,H_basis m,twoEnds_value a b,box_after a (by linarith [hx.1]),
      box_before' b (flip_mem m) (by linarith [hx.1]),a_flip,b_formula,a_formula,
      show r-(L-x)=x-(L-r) by ring,show capHeight (x-(L-r)) = 1-cos (x-(L-r)) from rfl,cos_sub]
    ring

theorem inserted_pentagon (a : p-s ∈ innerSector) (b : p+s ∈ innerSector) (q : 0 < s)
    (hu : u ∈ sector) (hr : r ∈ sector) (hj : j ∈ sector) (ht : t ∈ sector)
    (m : u+r < L) (n : j+t < L) (c : r = 0 ∨ j = 0)
    (e : Realizes K (band p s) (twoEnds u r) (twoEnds j t)) : ReuleauxPentagon K := by
  obtain ⟨w,_,f,g,h⟩ := e
  obtain ⟨x,y,z⟩ := band_trace w (Ioo_subset_Icc_self a) (Ioo_subset_Icc_self b) q f
  have one : ∀ x ∈ sector, angular K (L+x) = 1 + (1-2*1)*(H x+v (twoEnds u r) x) := by
    intro x hx
    rw [g hx,f₁,add_comm L x,H_shift]; ring
  have two : ∀ x ∈ sector, angular K (2*L+x) = 0 + (1-2*0)*(H x+v (twoEnds j t) x) := by
    intro x hx
    rw [h hx,f₂,add_comm (2*L) x,H_period x]; ring
  obtain ⟨i,k,l⟩ := ends_trace w hu hr m.le one
  obtain ⟨o,v',d⟩ := ends_trace w hj ht n.le two
  rw [sub_self,show L+(L-r)=2*L-r by ring] at k
  rw [show L+(L-r)=2*L-r by ring,← two_mul] at l
  rw [sub_zero,show 2*L+(L-t)=π-t by unfold L; ring] at v'
  rw [show 2*L+(L-t)=π-t by unfold L; ring,show 2*L+L=π by unfold L; ring] at d
  have w' := x.opposite w
  rw [sub_self,zero_add] at w'
  have u' := z.join i b.2.le (by linarith [hu.1])
  have d' := d.join w' (by linarith [ht.1]) (by linarith [a.1])
  have lp : π = 3*L := by unfold L; ring
  refine ⟨w,p-s,p+s,L+u,2*L+j-r,π-t,by linarith,by linarith [b.2,hu.1],
    by linarith [hj.1],by linarith [hr.1],by linarith [a.1,ht.1],y,u',?_,?_,d'⟩
  · rcases c with eq|eq
    · subst r
      rw [sub_zero] at k ⊢
      exact k.join o (by linarith) (by linarith [hj.1])
    · rw [eq,add_zero]; exact k
  · rcases c with eq|eq
    · rw [eq,sub_zero]; exact v'
    · subst j
      rw [add_zero] at v' ⊢
      exact l.join v' (by linarith [hr.1]) (by linarith)

end Reuleaux
