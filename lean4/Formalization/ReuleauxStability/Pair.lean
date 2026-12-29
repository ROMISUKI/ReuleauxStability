import Formalization.ReuleauxStability.Fit

/-! (3.3) The strict gain from jointly fitting two normalized kernels.
For two different sectors we estimate using the sum of the two depths,
which dominates the shorter distance modulo π. -/
noncomputable section
namespace Reuleaux
open Real Set

variable {p q x : ℝ}

lemma pair_same_fit (hp : p ∈ innerSector) (hq : q ∈ innerSector) :
    Fits (fun x => (U p x+U q x)/2) 0 0 (1-|p-q|/32) := by
  let d := |p-q|
  let e := 1-d/16
  have hd : 0 ≤ d := abs_nonneg _
  have hl : d ≤ L := abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hq.1,hp.2]⟩
  have he : 0 ≤ e := by unfold e; linarith [L_small]
  have hd' : e ≤ 1-|p-q|/32 := by change e ≤ 1-d/32; unfold e; linarith
  refine ⟨e,-e,0,?_,fun _ h => (edge_zero_a he _ h).trans hd',
    fun _ h => (edge_zero_b he _ h).trans hd'⟩
  intro x hx
  have id : (U p x+U q x)/2 - (a x*e-b x*(-e)) =
      (residual p x + residual q x)/2 + d*A x/16 := by unfold residual e A; ring
  rw [id]
  obtain ⟨p₁,p₂⟩ := residual_coarse hp hx
  obtain ⟨q₁,q₂⟩ := residual_coarse hq hx
  have tri : d ≤ |x-p| + |x-q| := by rw [abs_sub_comm x p]; exact abs_sub_le p x q
  change |(residual p x + residual q x)/2 + d*A x/16| ≤ 1-d/32
  apply abs_le.mpr
  constructor
  · linarith only [p₁,q₁,hd,mul_le_mul_of_nonneg_left (A_lower hx) hd]
  · linarith only [p₂,q₂,tri,hd,mul_le_mul_of_nonneg_left (A_coarse x) hd]

theorem pair_same (hp : p ∈ innerSector) (hq : q ∈ innerSector) :
    D (fun x => (U p x+U q x)/2) 0 0 ≤ 1-|p-q|/32 :=
  (pair_same_fit hp hq).bound

lemma adjacent_side (hp : p ∈ innerSector) (hq : q ∈ innerSector) (hx : x ∈ sector) :
    |U p x/2 - (a x*((q-p)/16)-b x*(-1/2))| ≤ 1-(p+q)/32 := by
  let z := (q-p)/16
  have bound : -1/8 ≤ z ∧ z ≤ 1/8 := by
    unfold z
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2,L_small]
  have id : U p x/2 - (a x*((q-p)/16)-b x*(-1/2)) =
      residual p x/2 + a x*(1/2-z) := by unfold residual A z; ring
  rw [id]
  obtain ⟨lo,hi⟩ := residual_coarse hp hx
  apply abs_le.mpr
  constructor
  · have h := mul_nonneg (a_bounds hx).1 (show 0 ≤ 1/2-z by linarith [bound.2])
    linarith [hp.2,hq.2,L_small]
  · have e := mul_le_mul_of_nonneg_right (a_drop hx).1
      (show 0 ≤ 1/2-z by linarith [bound.2])
    have e' := mul_le_mul_of_nonneg_right bound.2 hx.1
    have tri : p ≤ x + |x-p| := by linarith [neg_le_abs (x-p)]
    have hz : z = (q-p)/16 := rfl
    linarith only [hi,e,e',tri,hz,hp.1,hq.1,abs_nonneg (x-p)]

lemma pair_adjacent_fit (hp : p ∈ innerSector) (hq : q ∈ innerSector) :
    Fits (fun x => U p x/2) 0 (fun x => U q (L-x)/2) (1-(p+q)/32) := by
  refine ⟨(q-p)/16,-1/2,1/2,fun _ hx => adjacent_side hp hq hx,?_,?_⟩
  · intro x hx
    rw [Pi.zero_apply,show 0-(a x*(-1/2)-b x*(1/2)) = A x/2 by unfold A; ring,
      abs_of_nonneg (div_nonneg (A_nonneg hx) (by norm_num))]
    linarith [A_coarse x,hp.2,hq.2,L_small]
  · intro x hx
    have e := adjacent_side hq hp (flip_mem hx)
    rw [a_flip,b_flip,add_comm q p] at e
    rw [show a x*(1/2)-b x*((q-p)/16) = b x*((p-q)/16)-a x*(-1/2) by ring]
    exact e

theorem pair_adjacent (hp : p ∈ innerSector) (hq : q ∈ innerSector) :
    D (fun x => U p x/2) 0 (fun x => U q (L-x)/2) ≤
      1-min (p+q) (π-(p+q))/32 := by
  apply (pair_adjacent_fit hp hq).bound.trans
  linarith [min_le_left (p+q) (π-(p+q))]

end Reuleaux
