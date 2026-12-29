import Formalization.ReuleauxStability.SectorODE
import Formalization.ReuleauxStability.Rigidity

/-! Lemma 2.1 with all integer switches and the uniform norm on the
whole real line. The signed three-node fit has the same infimum. -/
noncomputable section
namespace Reuleaux
open Set Real

variable {K : Body} {f : ℝ → ℝ}

lemma all_switches {P : ℝ → Prop} (e : Function.Periodic P π)
    (a : P 0) (b : P L) (c : P (2*L)) (j : ℤ) : P (j*L) := by
  have t : (j:ℝ)*L = ((j%3:ℤ):ℝ)*L + ((j/3:ℤ):ℝ)*π := by
    have u : (j:ℝ) = ((j%3:ℤ):ℝ)+3*((j/3:ℤ):ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv j 3).symm
    unfold L
    linear_combination (π/3)*u
  rw [t,e.int_mul (j/3) _]
  rcases (show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega) with i|i|i
  · simpa only [i,Int.cast_zero,zero_mul] using a
  · simpa only [i,Int.cast_one,one_mul] using b
  · simpa only [i,Int.cast_ofNat] using c

lemma Nodes.vanish (n : Nodes K) (h : UnitWidth K) (j : ℤ) :
    angular K (j*L) - H (j*L) = 0 := by
  apply sub_eq_zero.mpr
  apply all_switches (P:=fun z => angular K z = H z) _
    (n.1.trans triangle_nodes.1.symm) (n.2.1.trans triangle_nodes.2.1.symm)
    (n.2.2.trans triangle_nodes.2.2.symm)
  intro x
  simp only [H,h.angular_pi,triangle_width.angular_pi,sub_right_inj]

lemma Oscillator.neg (h : Oscillator f) : Oscillator (-f) := by
  intro x hx
  obtain ⟨i,j⟩ := h x hx
  refine ⟨i.neg,?_⟩
  rw [deriv.neg']
  exact j.neg

theorem all_sectors_iff (f : ℝ → ℝ) :
    (Continuous f ∧ (∀ x, f (x+π) = -f x) ∧
      ∀ j : ℤ, Oscillator (fun x => f (j*L+x))) ↔
    ∃ u v φ : ℝ, ∀ x, f x = u*cos x + v*sin x + φ*deriv H x := by
  rw [← lemma_2_1_space]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun z hz => ?_⟩
    rcases hz with rfl|rfl|rfl
    · simpa using c 0
    · simpa using c 1
    · simpa using c 2
  rintro ⟨a,b,c⟩
  refine ⟨a,b,all_switches (P:=fun z => Oscillator (fun x => f (z+x))) ?_
    (c 0 (.inl rfl)) (c L (.inr (.inl rfl))) (c (2*L) (.inr (.inr rfl)))⟩
  intro z
  have t : (fun x => f (z+π+x)) = -(fun x => f (z+x)) := by
    funext x
    rw [add_right_comm,b,Pi.neg_apply]
  dsimp only
  rw [t]
  exact propext ⟨fun h => by simpa only [neg_neg] using h.neg,Oscillator.neg⟩

theorem free_nodes (a b c : ℝ) :
    ∃ f, PiecewiseSolution f ∧ f 0 = a ∧ f L = b ∧ f (2*L) = c := by
  obtain ⟨φ,p,i,j,k,_⟩ := nodal_parameters a (-b) c
  exact ⟨_,(tangent_iff _).mp ⟨φ,p,rfl⟩,i,neg_injective j,k⟩

lemma PiecewiseSolution.shift_nodes (h : PiecewiseSolution f) (j : ℤ) :
    PiecewiseSolution (fun x => f (j*L+x)) := by
  have i := (all_sectors_iff f).mpr ((lemma_2_1_space f).mp h)
  rw [lemma_2_1_space,← all_sectors_iff]
  refine ⟨h.1.comp (continuous_const.add continuous_id),fun x => ?_,fun k => ?_⟩
  · rw [← add_assoc,h.2.1]
  simpa only [Int.cast_add,add_mul,add_assoc] using i.2.2 (j+k)

lemma PiecewiseSolution.ext_nodes {g : ℝ → ℝ} (h : PiecewiseSolution f)
    (k : PiecewiseSolution g) (i : f 0 = g 0) (j : f L = g L) (l : f (2*L) = g (2*L)) :
    f = g := by
  have p : Function.Periodic (fun x => f x = g x) π := by
    intro x
    simp only [h.2.1,k.2.1,neg_inj]
  have e (z : ℝ) (hz : z = 0 ∨ z = L ∨ z = 2*L) (x : ℝ) (hx : x ∈ sector) :
      f (z+x) = g (z+x) := by
    rw [oscillator_interp (f:=fun y => f (z+y)) (h.1.comp (continuous_const.add continuous_id))
        (h.2.2 z hz) x hx,
      oscillator_interp (f:=fun y => g (z+y)) (k.1.comp (continuous_const.add continuous_id))
        (k.2.2 z hz) x hx]
    rcases hz with rfl|rfl|rfl
    · simp only [zero_add,i,j]
    · simp only [add_zero,← two_mul L,j,l]
    · simp only [add_zero,show 2*L+L=0+π by unfold L; ring,
        h.2.1,k.2.1,i,l]
  exact funext (three_sectors p (by simpa only [zero_add] using e 0 (.inl rfl))
    (e L (.inr (.inl rfl))) (e (2*L) (.inr (.inr rfl))))

theorem consecutive_nodes (j : ℤ) (a b c : ℝ) :
    ∃! f, PiecewiseSolution f ∧ f (j*L) = a ∧ f (j*L+L) = b ∧ f (j*L+2*L) = c := by
  obtain ⟨f,h,i,k,l⟩ := free_nodes a b c
  refine ⟨_,⟨h.shift_nodes (-j),?_,?_,?_⟩,?_⟩
  · simpa only [Int.cast_neg,neg_mul,neg_add_cancel] using i
  · simpa only [Int.cast_neg,neg_mul,neg_add_cancel_left] using k
  · simpa only [Int.cast_neg,neg_mul,neg_add_cancel_left] using l
  rintro g ⟨w,d,e,r⟩
  have u := (w.shift_nodes j).ext_nodes h (by simp only [add_zero,d,i]) (e.trans k.symm)
    (r.trans l.symm)
  funext x
  simpa only [Int.cast_neg,neg_mul,add_neg_cancel_left] using congrFun u ((-j:ℤ)*L+x)

def uniformError (K : Body) (f : ℝ → ℝ) := sSup (range (fun x => |angular K x-H x-f x|))
def tangentDistance (K : Body) := sInf {e | ∃ f, PiecewiseSolution f ∧ uniformError K f = e}

lemma uniformError_max (h : UnitWidth K) (a : PiecewiseSolution f) :
    IsGreatest (range (fun x => |angular K x-H x-f x|)) (uniformError K f) := by
  let u := fun x => |angular K x-H x-f x|
  have c : Continuous u := ((continuous_angular K).sub (continuous_angular triangle) |>.sub a.1).abs
  have e : Function.Periodic u π := by
    intro x
    simp only [u,H,h.angular_pi,triangle_width.angular_pi,a.2.1]
    rw [show 1-angular K x-(1-angular triangle x)- -f x =
      -(angular K x-angular triangle x-f x) by ring,abs_neg]
  have t : range u = u '' Icc 0 π := by
    refine Subset.antisymm ?_ (image_subset_range ..)
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x 0
    rw [zero_add] at hj
    exact ⟨_,Ico_subset_Icc_self hj,e.sub_zsmul_eq j⟩
  have k : IsCompact (range u) := t.symm ▸ (isCompact_Icc.image c)
  exact k.isGreatest_sSup (range_nonempty _)

theorem tangentDistance_eq (h : UnitWidth K) (n : Nodes K) :
    tangentDistance K = linearDist K := by
  have i : PiecewiseSolution (tangent 0 0) := (tangent_iff _).mp ⟨0,0,rfl⟩
  have l (g : ℝ → ℝ) (b : PiecewiseSolution g) :
      Fits (f₀ K) (f₁ K) (f₂ K) (uniformError K g) := by
    obtain ⟨φ,p,rfl⟩ := (tangent_iff _).mpr b
    exact tangent_fit (φ:=φ) (p:=p) fun x => (uniformError_max h b).2 ⟨x,rfl⟩
  apply le_antisymm
  · apply (l _ i).lower
    intro r u
    obtain ⟨φ,p,_,a⟩ := fit_tangent h n u
    have b := (tangent_iff (tangent φ p)).mp ⟨φ,p,rfl⟩
    obtain ⟨x,hx⟩ := (uniformError_max h b).1
    refine le_trans (csInf_le (s:={e | ∃ f, PiecewiseSolution f ∧ uniformError K f = e})
      ⟨0,?_⟩ ⟨_,b,rfl⟩) (hx.symm.trans_le (a x))
    rintro _ ⟨_,v,rfl⟩
    exact (l _ v).nonneg
  refine le_csInf (s:={e | ∃ f, PiecewiseSolution f ∧ uniformError K f = e})
    ⟨_,_,i,rfl⟩ ?_
  rintro _ ⟨_,v,rfl⟩
  exact (l _ v).bound

theorem lemma_2_1 :
    (∀ K : Body, UnitWidth K → ∃ g : Motion, ∀ j : ℤ, angular (moved K g) (j*L)-H (j*L) = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ K : Body, UnitWidth K → d K ≤ L/48 →
      ∃ g : Motion, (∀ j : ℤ, angular (moved K g) (j*L)-H (j*L) = 0) ∧
        (∀ x, |angular (moved K g) x-H x| ≤ 245*d K) ∧
        |d K-tangentDistance (moved K g)| ≤ C*d K^2 := by
  obtain ⟨C,p,b⟩ := linearization
  refine ⟨fun K h => ?_,C,p,fun K h e => ?_⟩
  · obtain ⟨m,n⟩ := matching h
    exact ⟨m,n.vanish (h.move m)⟩
  obtain ⟨m,n,i,j⟩ := b K h e
  exact ⟨m,n.vanish (h.move m),(hausdorff_angular _ _ (dist_nonneg.trans i)).mp i,
    by rwa [tangentDistance_eq (h.move m) n]⟩

end Reuleaux
