import Formalization.ReuleauxStability.Heptagon
import Formalization.ReuleauxStability.ThreeShifts

/-! On each sector the interior intervals reverse the radius; moving
the old switches only changes the two end pieces. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Set Real

variable {p q s t u r i j z d x y : ℝ} {K : Body} {μ ν : Measure ℝ}

structure Inside (p s : ℝ) : Prop where
  pos : 0 < s
  lo : 0 < p-s
  hi : p+s < L

lemma Inside.cap (a : Inside p s) : band p s ≤ box L :=
  Measure.restrict_mono (Ioc_subset_Ioc a.lo.le a.hi.le) le_rfl

lemma Inside.both (a : Inside p s) : p-s ∈ sector ∧ p+s ∈ sector :=
  ⟨⟨a.lo.le,by linarith [a.hi,a.pos]⟩,⟨by linarith [a.lo,a.pos],a.hi.le⟩⟩

private lemma interior_piece {h k m : ℝ} (a : Inside p s)
    (b : Piece (v (box (p+s))) i j h) (c : Piece (v (box (p-s))) i j k)
    (e : m = h-k) : Piece (v (band p s)) i j m := by
  obtain ⟨α,β,f⟩ := b
  obtain ⟨γ,δ,g⟩ := c
  refine ⟨α-γ,β-δ,fun x hx => ?_⟩
  rw [inserted_value a.both.1 a.both.2 a.pos.le,f x hx,g x hx,e]
  ring

lemma Inside.before (a : Inside p s) (b : 0 ≤ i) (c : j ≤ p-s) :
    Piece (v (band p s)) i j 0 :=
  interior_piece a (before_piece a.both.2 b (by linarith [a.pos]))
    (before_piece a.both.1 b c) (by norm_num)

lemma Inside.during (a : Inside p s) : Piece (v (band p s)) (p-s) (p+s) (-1) :=
  interior_piece a (before_piece a.both.2 a.lo.le le_rfl)
    (after_piece a.both.1 le_rfl) (by norm_num)

lemma Inside.beyond (a : Inside p s) (b : p+s ≤ i) : Piece (v (band p s)) i j 0 :=
  interior_piece a (after_piece a.both.2 b)
    (after_piece a.both.1 (by linarith [a.pos])) (by norm_num)

private lemma combine_piece {h k m : ℝ} (a : μ ≤ box L) (b : ν ≤ box L)
    (c : Piece (v μ) i j h) (e : Piece (v ν) i j k) (f : m = h+k) :
    Piece (v (μ+ν)) i j m := by
  obtain ⟨α,β,g⟩ := c
  obtain ⟨γ,δ,l⟩ := e
  refine ⟨α+γ,β+δ,fun x hx => ?_⟩
  rw [add_v a b,Pi.add_apply,g x hx,l x hx,f]
  ring

structure PaddedArc (K : Body) (z d : ℝ) (μ : Measure ℝ) (u r : ℝ) : Prop where
  width : UnitWidth K
  cap : μ ≤ box L
  left : u ∈ sector
  right : r ∈ sector
  room : u+r < L
  formula : ∀ x ∈ sector, angular K (z+x) = d + (1-2*d)*(H x+v (μ+twoEnds u r) x)

private lemma padded_piece {h k m n : ℝ} (a : PaddedArc K z d μ u r)
    (b : 0 ≤ i) (c : j ≤ L) (l : i ≤ j)
    (f : Piece (v μ) i j h) (g : Piece (v (box u)) i j k)
    (q : Piece (fun x => v (box r) (L-x)) i j m)
    (w : n = d+(1-2*d)*(1+h+k+m)) : Trace K (z+i) (z+j) n := by
  obtain ⟨α,β,e⟩ := f
  obtain ⟨γ,δ,v₁⟩ := g
  obtain ⟨ρ,σ,v₂⟩ := q
  dsimp only at v₂
  apply trace_closed a.width l
  refine ⟨(1-2*d)*(-1/2+α+γ+ρ),(1-2*d)*(-kappa/2+β+δ+σ),fun x hx => ?_⟩
  have t : x ∈ sector := ⟨b.trans hx.1,hx.2.trans c⟩
  rw [a.formula x t,H_basis t,add_v a.cap (twoEnds_cap a.left a.right a.room.le),
    Pi.add_apply,twoEnds_value a.left a.right,e x hx,v₁ x hx,v₂ x hx,w]
  ring

private lemma padded_edges (a : PaddedArc K z d μ u r)
    (b : Piece (v μ) 0 u 0) (c : Piece (v μ) (L-r) L 0) :
    Trace K z (z+u) d ∧ Trace K (z+L-r) (z+L) d := by
  have l := a.room
  constructor
  · simpa only [add_zero] using padded_piece (n:=d) a le_rfl a.left.2 a.left.1 b
      (before_piece a.left le_rfl le_rfl) (flip_piece (after_piece a.right (by linarith))) (by ring)
  rw [add_sub_assoc]
  exact padded_piece a (flip_mem a.right).1 le_rfl (flip_mem a.right).2 c
    (after_piece a.left (by linarith))
    (flip_piece (before_piece a.right (by linarith) (by linarith))) (by ring)

private lemma padded_inner {h n : ℝ} (a : PaddedArc K z d μ u r)
    (b : u ≤ i) (c : j ≤ L-r) (l : i ≤ j) (f : Piece (v μ) i j h)
    (e : n = d+(1-2*d)*(1+h)) : Trace K (z+i) (z+j) n :=
  padded_piece a (a.left.1.trans b) (c.trans (flip_mem a.right).2) l f
    (after_piece a.left b) (flip_piece (after_piece a.right (by linarith))) (by rw [e]; ring)

lemma single_arcs (a : PaddedArc K z d (band p s) u r) (b : Inside p s)
    (l : u < p-s) (h : p+s < L-r) :
    Trace K z (z+u) d ∧ Trace K (z+u) (z+(p-s)) (1-d) ∧
    Trace K (z+(p-s)) (z+(p+s)) d ∧ Trace K (z+(p+s)) (z+L-r) (1-d) ∧
    Trace K (z+L-r) (z+L) d := by
  obtain ⟨e,f⟩ := padded_edges a (b.before le_rfl l.le) (b.beyond h.le)
  refine ⟨e,?_,?_,?_,f⟩
  · exact padded_inner a le_rfl (by linarith [b.pos]) l.le (b.before a.left.1 le_rfl) (by ring)
  · exact padded_inner a l.le h.le (by linarith [b.pos]) b.during (by ring)
  rw [add_sub_assoc]
  exact padded_inner a (by linarith [b.pos]) le_rfl h.le (b.beyond le_rfl) (by ring)

lemma double_arcs (a : PaddedArc K 0 0 (band p s+band q t) u r)
    (b : Inside p s) (c : Inside q t) (l : u < p-s) (h : q+t < L-r) (m : p+s < q-t) :
    Trace K 0 u 0 ∧ Trace K u (p-s) 1 ∧ Trace K (p-s) (p+s) 0 ∧
    Trace K (p+s) (q-t) 1 ∧ Trace K (q-t) (q+t) 0 ∧
    Trace K (q+t) (L-r) 1 ∧ Trace K (L-r) L 0 := by
  have s₀ := b.pos
  have t₀ := c.pos
  have f := combine_piece (m:=0) b.cap c.cap (b.before le_rfl l.le)
    (c.before le_rfl (by linarith)) (by norm_num)
  have g := combine_piece (m:=0) b.cap c.cap (j:=L) (b.beyond (by linarith : p+s ≤ L-r))
    (c.beyond h.le) (by norm_num)
  obtain ⟨v₁,v₂⟩ := padded_edges a f g
  have r₁ := padded_inner (n:=1) a le_rfl (by linarith) l.le
    (combine_piece (m:=0) b.cap c.cap (b.before a.left.1 le_rfl)
      (c.before a.left.1 (by linarith)) (by norm_num)) (by norm_num)
  have r₂ := padded_inner (n:=0) a l.le (by linarith) (by linarith)
    (combine_piece (m:=-1) b.cap c.cap b.during (c.before b.lo.le m.le) (by norm_num)) (by norm_num)
  have r₃ := padded_inner (n:=1) a (by linarith) (by linarith) m.le
    (combine_piece (m:=0) b.cap c.cap (b.beyond le_rfl)
      (c.before b.both.2.1 le_rfl) (by norm_num)) (by norm_num)
  have r₄ := padded_inner (n:=0) a (by linarith) h.le (by linarith)
    (combine_piece (m:=-1) b.cap c.cap (b.beyond m.le) c.during (by norm_num)) (by norm_num)
  have r₅ := padded_inner (n:=1) a (by linarith) le_rfl h.le
    (combine_piece (m:=0) b.cap c.cap (b.beyond (by linarith)) (c.beyond le_rfl)
      (by norm_num)) (by norm_num)
  simp only [zero_add] at v₁ v₂ r₁ r₂ r₃ r₄ r₅
  exact ⟨v₁,r₁,r₂,r₃,r₄,r₅,v₂⟩

/-- Across an original node exactly one of the two possible strips
can have positive length. The two traces meet at the shifted node. -/
lemma shifted_node {h k : ℝ} (l : i < z-max (-x) 0) (b : z+max x 0 < j)
    (f : Trace K i (z-max (-x) 0) h) (g : Trace K (z-max (-x) 0) z k)
    (a : Trace K z (z+max x 0) h) (c : Trace K (z+max x 0) j k) :
    Trace K i (z+x) h ∧ Trace K (z+x) j k := by
  rcases le_total 0 x with p|p
  · rw [max_eq_right (neg_nonpos.mpr p),sub_zero] at l f
    rw [max_eq_left p] at a c
    exact ⟨f.join a l.le (by linarith),c⟩
  rw [max_eq_left (neg_nonneg.mpr p),sub_neg_eq_add] at f g
  rw [max_eq_right p,add_zero] at b c
  exact ⟨f,g.join c (by linarith) b.le⟩

end Reuleaux
