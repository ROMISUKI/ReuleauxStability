import Formalization.ReuleauxStability.Rays
import Formalization.ReuleauxStability.Symmetry

/-! Projections of all six pieces of the boundary lie between the two
support lines, with both bounds attained. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory
open scoped RealInnerProductSpace

variable {μ ν ξ : Measure ℝ} {x t : ℝ}

lemma harmonic_period (p : ℂ) : Function.Periodic (harmonic p) (2*π) := by
  intro x
  rw [harmonic,harmonic,normal_period x]

lemma ray_period (h : μ ≤ box L) (t : ℝ) :
    Function.Periodic (innerRay μ t) (2*π) ∧ Function.Periodic (outerRay μ t) (2*π) := by
  obtain ⟨p,e⟩ := inner_project h t
  obtain ⟨q,f⟩ := outer_project h t
  rw [← funext e,← funext f]
  exact ⟨harmonic_period p,harmonic_period q⟩

def window (μ : Measure ℝ) (x : ℝ) := Icc (arcH μ x - 1) (arcH μ x)
def insideRays (μ : Measure ℝ) (t x : ℝ) (I : Set ℝ) :=
  innerRay μ t x ∈ I ∧ outerRay μ t x ∈ I

lemma own_window (h : μ ≤ box L) (hx : x ∈ sector) (ht : t ∈ sector) :
    insideRays μ t x (window μ x) := by
  have b : innerRay μ x x ≤ innerRay μ t x ∧ outerRay μ t x ≤ outerRay μ x x := by
    rcases le_total t x with l|l
    · exact rays_increase h ht hx l le_rfl (by linarith [hx.2,ht.1,L_half_pi,pi_pos])
    · exact rays_decrease h hx ht l le_rfl (by linarith [ht.2,hx.1,L_half_pi,pi_pos])
  have r : innerRay μ t x ≤ outerRay μ t x := le_add_of_nonneg_right
    (cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [L_half_pi,hx.1,ht.2]) (by linarith [L_half_pi,hx.2,ht.1]))
  rw [(ray_diag h hx).1,(ray_diag h hx).2] at b
  exact ⟨⟨b.1,r.trans b.2⟩,⟨b.1.trans r,b.2⟩⟩

lemma other_windows (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) (hx : x ∈ sector) (ht : t ∈ sector) :
    insideRays ν t (x+2*L) (window μ x) ∧ insideRays ξ t (x-2*L) (window μ x) := by
  have eπ : π = 3*L := by unfold L; ring
  obtain ⟨a,b⟩ := own_window h hx L_mem
  obtain ⟨c,d⟩ := own_window h hx zero_mem
  obtain ⟨e,f⟩ := ray_join h j.1 x
  obtain ⟨g,i⟩ := ray_join k j.2.1 (x+2*L)
  obtain ⟨o,p⟩ := ray_join l j.2.2 (x-2*L)
  rw [show x+2*L+2*L=x-2*L+2*π by linarith,(ray_period l 0).1 _] at g
  rw [show x+2*L+2*L=x-2*L+2*π by linarith,(ray_period l 0).2 _] at i
  rw [sub_add_cancel] at o p
  rw [e] at b
  rw [f] at a
  rw [← o] at c
  rw [← p] at d
  have u := rays_increase k zero_mem ht ht.1 (x:=x+2*L)
    (by linarith [ht.2,hx.1,L_pos]) (by linarith [hx.2])
  have v := rays_increase k ht L_mem ht.2 (x:=x+2*L)
    (by linarith [hx.1,L_pos]) (by linarith [ht.1,hx.2])
  have w := rays_decrease l zero_mem ht ht.1 (x:=x-2*L)
    (by linarith [hx.2,L_pos]) (by linarith [ht.2,hx.1])
  have z := rays_decrease l ht L_mem ht.2 (x:=x-2*L)
    (by linarith [hx.2,ht.1,L_pos]) (by linarith [hx.1])
  rw [g,i] at v
  exact ⟨⟨⟨c.1.trans (z.2.trans (w.2.trans v.1)),u.1.trans b.2⟩,
      ⟨a.1.trans u.2,v.2.trans (w.1.trans (z.1.trans d.2))⟩⟩,
    ⟨⟨a.1.trans (u.2.trans (v.2.trans w.1)),z.1.trans d.2⟩,
      ⟨c.1.trans z.2,w.2.trans (v.1.trans (u.1.trans b.2))⟩⟩⟩

def stripSet (μ : Measure ℝ) (z : ℝ) : Set ℂ :=
  ⋂ x ∈ sector, {p | harmonic p (x+z) ∈ window μ x}

def region (μ ν ξ : Measure ℝ) (z : ℝ) : Set ℂ :=
  stripSet μ z ∩ (stripSet ν (z-2*L) ∩ stripSet ξ (z+2*L))

lemma mem_strip {z : ℝ} {p : ℂ} : p ∈ stripSet μ z ↔
    ∀ x ∈ sector, harmonic p (x+z) ∈ window μ x := by simp [stripSet]

lemma region_cycle (μ ν ξ : Measure ℝ) (z : ℝ) :
    region μ ν ξ z = region ν ξ μ (z-2*L) := by
  have e : stripSet ξ (z-2*L-2*L) = stripSet ξ (z+2*L) := by
    ext p
    rw [mem_strip,mem_strip,show z+2*L=z-2*L-2*L+2*π by unfold L; ring]
    simp only [← add_assoc,harmonic_period p _]
  rw [region,region,sub_add_cancel,e,← inter_assoc (stripSet ν _),inter_comm]

lemma shifted_project {F : ℝ → ℝ} (b : ∃ p : ℂ, ∀ x, harmonic p x = F x) (z : ℝ) :
    ∃ p : ℂ, ∀ x, harmonic p (x+z) = F x := by
  obtain ⟨p,e⟩ := b
  refine ⟨normal z * p,fun x => ?_⟩
  rw [← e,harmonic,harmonic,normal_add,mul_comm (normal x),Complex.inner,Complex.inner,map_mul]
  have r : normal z * starRingEnd ℂ (normal z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,normal_norm]; norm_num
  rw [show normal z*p*(starRingEnd ℂ (normal z)*starRingEnd ℂ (normal x)) =
    normal z * starRingEnd ℂ (normal z)*(p*starRingEnd ℂ (normal x)) by ring,r,one_mul]

lemma Matched.cycle (j : Matched μ ν ξ) : Matched ν ξ μ := ⟨j.2.1,j.2.2,j.1⟩

lemma region_contact (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (j : Matched μ ν ξ) (z : ℝ) (ht : t ∈ sector) :
    (∃ p ∈ region μ ν ξ z, harmonic p (t+z) = arcH μ t - 1) ∧
    (∃ p ∈ region μ ν ξ z, harmonic p (t+z) = arcH μ t) := by
  obtain ⟨p,u⟩ := shifted_project (inner_project h t) z
  obtain ⟨q,v⟩ := shifted_project (outer_project h t) z
  have aux : ∀ (m : Measure ℝ) (r : ℝ),
      (∀ x ∈ sector, insideRays μ t (x+r) (window m x)) →
      p ∈ stripSet m (z+r) ∧ q ∈ stripSet m (z+r) := by
    intro m r e
    rw [mem_strip,mem_strip]
    constructor <;> intro x hx <;> rw [add_comm z,← add_assoc]
    · rw [u]; exact (e _ hx).1
    · rw [v]; exact (e _ hx).2
  have a := aux μ 0 (fun x hx => by rw [add_zero]; exact own_window h hx ht)
  have b := aux ν (-(2*L)) (fun x hx => (other_windows k l h j.cycle hx ht).2)
  have c := aux ξ (2*L) (fun x hx => (other_windows l h k j.cycle.cycle hx ht).1)
  rw [add_zero] at a
  exact ⟨⟨p,⟨a.1,b.1,c.1⟩,(u t).trans (ray_diag h ht).2⟩,
    ⟨q,⟨a.2,b.2,c.2⟩,(v t).trans (ray_diag h ht).1⟩⟩

end Reuleaux
