import Formalization.ReuleauxStability.BandArcs

/-! Seven alternating traces on a half-turn. The two intervals may
belong to one sector or to consecutive sectors, in either case with
arbitrary relative lengths. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set

variable {K : Body} {D₀ p q s t x y z u r d : ℝ} {μ ν ξ : Measure ℝ}

structure Margins (p s D₀ : ℝ) : Prop where
  pos : 0 < s
  lo : D₀ < p-s
  hi : p+s < L-D₀

lemma Margins.inside (a : Margins p s D₀) (h : 0 ≤ D₀) : Inside p s :=
  ⟨a.pos,h.trans_lt a.lo,a.hi.trans_le (sub_le_self _ h)⟩

lemma Margins.left (a : Margins p s D₀) (h : |x| ≤ D₀) : max x 0 < p-s :=
  (pad_bounds h).1.2.trans_lt a.lo

lemma Margins.right (a : Margins p s D₀) (h : |x| ≤ D₀) : p+s < L-max (-x) 0 :=
  a.hi.trans_le (sub_le_sub_left (pad_bounds h).2.2 _)

private lemma three_charts (l : 2*D₀ < L) (i : |x| ≤ D₀) (j : |y| ≤ D₀) (k : |z| ≤ D₀)
    (a : μ ≤ box L) (b : ν ≤ box L) (c : ξ ≤ box L)
    (e : Realizes K (μ + padding x y) (ν + padding y z) (ξ + padding z x)) :
    PaddedArc K 0 0 μ (max x 0) (max (-y) 0) ∧
    PaddedArc K L 1 ν (max y 0) (max (-z) 0) ∧
    PaddedArc K (2*L) 0 ξ (max z 0) (max (-x) 0) := by
  obtain ⟨x₁,y₁,a₁,_⟩ := pad_small i j l
  obtain ⟨y₂,z₁,b₁,_⟩ := pad_small j k l
  obtain ⟨z₂,x₂,c₁,_⟩ := pad_small k i l
  obtain ⟨w,_,f,g,h⟩ := e
  refine ⟨⟨w,a,x₁,y₁,a₁,?_⟩,⟨w,b,y₂,z₁,b₁,?_⟩,⟨w,c,z₂,x₂,c₁,?_⟩⟩
  · intro t ht
    rw [← padding,f ht,f₀,zero_add]; ring
  · intro t ht
    rw [← padding,g ht,f₁,add_comm L t,H_shift]; ring
  · intro t ht
    rw [← padding,h ht,f₂,add_comm (2*L) t,H_period]; ring

private lemma no_band (a : PaddedArc K z d 0 u r) :
    Trace K z (z+u) d ∧ Trace K (z+u) (z+L-r) (1-d) ∧ Trace K (z+L-r) (z+L) d := by
  rw [add_sub_assoc]
  apply ends_trace a.width a.left a.right a.room.le
  intro t ht
  simpa only [zero_add] using a.formula t ht

private lemma around_zero {i j : ℝ} (w : UnitWidth K)
    (l : i < π-max (-x) 0) (b : max x 0 < j)
    (f : Trace K i (π-max (-x) 0) 1) (g : Trace K (π-max (-x) 0) π 0)
    (a : Trace K 0 (max x 0) 0) (c : Trace K (max x 0) j 1) :
    Trace K i (π+x) 1 ∧ Trace K (π+x) (j+π) 0 := by
  have i₁ := a.opposite w
  have i₂ := c.opposite w
  rw [zero_add,sub_zero,add_comm (max x 0)] at i₁
  rw [sub_self,add_comm (max x 0)] at i₂
  exact shifted_node l (by linarith : π+max x 0 < j+π) f g i₁ i₂

lemma same_sector_seven (l : 2*D₀ < L) (i : |x| ≤ D₀) (j : |y| ≤ D₀) (k : |z| ≤ D₀)
    (b : Margins p s D₀) (c : Margins q t D₀) (m : p+s < q-t)
    (a : band p s + band q t ≤ box L)
    (e : Realizes K (band p s+band q t+padding x y) (0+padding y z) (0+padding z x)) :
    ReuleauxHeptagon K := by
  have h := (abs_nonneg _).trans i
  obtain ⟨f,g,w⟩ := three_charts (μ:=band p s+band q t) (ν:=0) (ξ:=0)
    l i j k a (fun _ => bot_le) (fun _ => bot_le) e
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆,f₇⟩ := double_arcs f (b.inside h) (c.inside h)
    (b.left i) (c.right j) m
  obtain ⟨g₁,g₂,g₃⟩ := no_band g
  obtain ⟨w₁,w₂,w₃⟩ := no_band w
  have P : 2*L+L=π := by unfold L; ring
  rw [← two_mul,sub_self] at g₂
  rw [← two_mul] at g₃
  rw [P,sub_zero] at w₂
  rw [P] at w₃
  have A : L+max y 0 < 2*L-max (-z) 0 := by linarith [g.room]
  have B : 2*L+max z 0 < π-max (-x) 0 := by linarith [w.room]
  obtain ⟨u₁,u₂⟩ := shifted_node (c.right j) A f₆ f₇ g₁ g₂
  obtain ⟨v₁,v₂⟩ := shifted_node (i:=L+y) (by linarith [le_max_left y (0:ℝ)]) B u₂ g₃ w₁ w₂
  obtain ⟨r₁,r₂⟩ := around_zero e.1 (i:=2*L+z)
    (by linarith [le_max_left z (0:ℝ)]) (b.left i) v₂ w₃ f₁ f₂
  obtain ⟨i₁,i₂⟩ := abs_le.mp i
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  exact ⟨e.1,p-s,p+s,q-t,q+t,L+y,2*L+z,π+x,by linarith [b.pos],m,
    by linarith [c.pos],by linarith [c.hi],by linarith,by linarith,by linarith [b.lo],
    f₃,f₄,f₅,u₁,v₁,r₁,r₂⟩

lemma next_sector_seven (l : 2*D₀ < L) (i : |x| ≤ D₀) (j : |y| ≤ D₀) (k : |z| ≤ D₀)
    (b : Margins p s D₀) (c : Margins q t D₀)
    (e : Realizes K (band p s+padding x y) (band q t+padding y z) (0+padding z x)) :
    ReuleauxHeptagon K := by
  have h := (abs_nonneg _).trans i
  obtain ⟨f,g,w⟩ := three_charts (μ:=band p s) (ν:=band q t) (ξ:=0)
    l i j k (b.inside h).cap (c.inside h).cap (fun _ => bot_le) e
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := single_arcs f (b.inside h) (b.left i) (b.right j)
  obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := single_arcs g (c.inside h) (c.left j) (c.right k)
  obtain ⟨w₁,w₂,w₃⟩ := no_band w
  have P : 2*L+L=π := by unfold L; ring
  simp only [zero_add,sub_zero] at f₁ f₂ f₃ f₄ f₅
  simp only [← two_mul,sub_self] at g₂ g₄ g₅
  rw [P,sub_zero] at w₂
  rw [P] at w₃
  have B : 2*L+max z 0 < π-max (-x) 0 := by linarith [w.room]
  obtain ⟨u₁,u₂⟩ := shifted_node (b.right j)
    (by linarith [c.left j] : L+max y 0 < L+(q-t)) f₄ f₅ g₁ g₂
  obtain ⟨v₁,v₂⟩ := shifted_node (by linarith [c.right k] : L+(q+t) < 2*L-max (-z) 0)
    B g₄ g₅ w₁ w₂
  obtain ⟨r₁,r₂⟩ := around_zero e.1 (i:=2*L+z)
    (by linarith [le_max_left z (0:ℝ)]) (b.left i) v₂ w₃ f₁ f₂
  obtain ⟨i₁,i₂⟩ := abs_le.mp i
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  exact ⟨e.1,p-s,p+s,L+y,L+(q-t),L+(q+t),2*L+z,π+x,by linarith [b.pos],
    by linarith [b.hi],by linarith [c.lo],by linarith [c.pos],by linarith [c.hi],
    by linarith,by linarith [b.lo],f₃,u₁,u₂,g₃,v₁,r₁,r₂⟩

lemma ReuleauxHeptagon.rotate (e : ReuleauxHeptagon K) (z : ℝ) :
    ReuleauxHeptagon (rotateBody K z) := by
  obtain ⟨w,a,b,c,d,e,f,g,i,j,k,l,m,n,o,r,s,t,u,v,y,q⟩ := e
  refine ⟨w.rotate z,a-z,b-z,c-z,d-z,e-z,f-z,g-z,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,r.rotate w i z,s.rotate w j z,
    t.rotate w k z,u.rotate w l z,v.rotate w m z,y.rotate w n z,?_⟩
  rw [show a-z+π=a+π-z by ring]
  exact q.rotate w o z

end Reuleaux
