import Formalization.ReuleauxStability.SevenArcs

/-! §3, lines 361–364. A site is an interior normal modulo π, in
one of the three signed sectors. `s` and `t` are angular half-lengths.
The heptagon is a conclusion of the construction. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set Filter
open scoped Topology

structure InteriorNormal where
  idx : Fin 3
  coord : ℝ
  inside : coord ∈ innerSector

def InteriorNormal.offset (P : InteriorNormal) := ![(0:ℝ),L,2*L] P.idx
def InteriorNormal.angle (P : InteriorNormal) := P.offset + P.coord
def InteriorNormal.part (P : InteriorNormal) (s : ℝ) (i : Fin 3) : Measure ℝ :=
  if P.idx = i then band P.coord s else 0

def Corrected (K : Body) (μ ν ξ : Measure ℝ) (D₀ : ℝ) :=
  UnitWidth K ∧ Nodes K ∧ ∃ x y z, |x| ≤ D₀ ∧ |y| ≤ D₀ ∧ |z| ≤ D₀ ∧
    μ₀ K = μ + padding x y ∧ μ₁ K = ν + padding y z ∧ μ₂ K = ξ + padding z x

def TwoInserted (K : Body) (P Q : InteriorNormal) (s t : ℝ) :=
  Corrected K (P.part s 0 + Q.part t 0) (P.part s 1 + Q.part t 1)
    (P.part s 2 + Q.part t 2) (4*(s+t))

variable {K : Body} {P Q : InteriorNormal} {μ ν ξ : Measure ℝ} {p q s t D₀ : ℝ}

lemma InteriorNormal.offset_mem (P : InteriorNormal) : P.offset ∈ Icc 0 (2*L) := by
  rcases P with ⟨i,x,h⟩
  fin_cases i
  · exact ⟨le_rfl,by change 0 ≤ 2*L; linarith [L_pos]⟩
  · exact ⟨L_pos.le,by change L ≤ 2*L; linarith [L_pos]⟩
  exact ⟨by change 0 ≤ 2*L; linarith [L_pos],le_rfl⟩

lemma InteriorNormal.angle_mem (P : InteriorNormal) : P.angle ∈ Ioo 0 π := by
  rw [InteriorNormal.angle]
  exact ⟨add_pos_of_nonneg_of_pos P.offset_mem.1 P.inside.1,
    by linarith [P.offset_mem.2,P.inside.2,show π=3*L by unfold L; ring]⟩

lemma interior_normal_of_angle (h : p ∈ Ioo 0 π) (a : p ≠ L) (b : p ≠ 2*L) :
    ∃ P : InteriorNormal, P.angle = p := by
  rcases lt_or_gt_of_ne a with u|u
  · exact ⟨⟨0,p,h.1,u⟩,zero_add _⟩
  rcases lt_or_gt_of_ne b with v|v
  · exact ⟨⟨1,p-L,by linarith,by linarith⟩,add_sub_cancel ..⟩
  exact ⟨⟨2,p-2*L,by linarith,by linarith [h.2,show π=3*L by unfold L; ring]⟩,add_sub_cancel ..⟩

lemma TwoInserted.swap (a : TwoInserted K P Q s t) : TwoInserted K Q P t s := by
  rw [TwoInserted,add_comm t s,add_comm (Q.part t 0),add_comm (Q.part t 1),add_comm (Q.part t 2)]
  exact a

lemma TwoInserted.matching (a : TwoInserted K P Q s t) :
    Matched (μ₀ K) (μ₁ K) (μ₂ K) := matched_equations a.1 a.2.1

lemma band_mass_eq (h : 0 < s) (p : ℝ) : mass (band p s) = 2*s := by
  rw [mass,band,measureReal_restrict_apply_univ,Real.volume_real_Ioc,max_eq_left (by linarith)]
  ring

private lemma no_room_needed (h : 0 ≤ D₀) : Room 0 D₀ :=
  ⟨fun _ => bot_le,by simpa [mass] using (show 0 ≤ D₀/2 by linarith)⟩

private lemma band_room (a : Margins p s D₀) (c : 4*s ≤ D₀) : Room (band p s) D₀ :=
  ⟨Measure.restrict_mono (Ioc_subset_Ioc a.lo.le a.hi.le) le_rfl,
    by rw [band_mass_eq a.pos]; linarith⟩

private lemma joint_room (a : Margins p s D₀) (b : Margins q t D₀)
    (m : p+s < q-t) (d : 4*(s+t) = D₀) : Room (band p s + band q t) D₀ := by
  have h : 0 ≤ D₀ := by linarith [a.pos,b.pos]
  constructor
  · have e : Disjoint (Ioc (p-s) (p+s)) (Ioc (q-t) (q+t)) :=
      disjoint_left.mpr fun _ u v => by linarith [u.2,v.1]
    rw [band,band,← Measure.restrict_union e measurableSet_Ioc]
    exact Measure.restrict_mono (union_subset (Ioc_subset_Ioc a.lo.le a.hi.le)
      (Ioc_subset_Ioc b.lo.le b.hi.le)) le_rfl
  have := cap_finite (a.inside h).cap
  have := cap_finite (b.inside h).cap
  rw [mass,measureReal_add_apply,← mass,← mass,band_mass_eq a.pos,band_mass_eq b.pos]
  linarith

private def Seven (μ ν ξ : Measure ℝ) (D₀ : ℝ) :=
  ∃ K, ReuleauxHeptagon K ∧ Corrected K μ ν ξ D₀

private lemma Seven.cycle (a : Seven μ ν ξ D₀) : Seven ξ μ ν D₀ := by
  obtain ⟨K,k,w,n,x,y,z,i,j,l,u,v,r⟩ := a
  obtain ⟨g,h,f⟩ := cycle_measures K
  exact ⟨arc₂ K,k.rotate _,w.rotate _,cycle_nodes w n,z,x,y,l,i,j,g.trans r,h.trans u,f.trans v⟩

private lemma same_seven (a : Margins p s D₀) (b : Margins q t D₀)
    (m : p+s < q-t) (d : 4*(s+t) = D₀) (l : 2*D₀ < L) (u : D₀ ≤ 1/16) :
    Seven (band p s+band q t) 0 0 D₀ := by
  have h : D₀ ∈ sector := ⟨by linarith [a.pos,b.pos],by linarith [L_pos]⟩
  have r := joint_room a b m d
  obtain ⟨K,x,y,z,i,j,k,e,w⟩ := close_three h l u r (no_room_needed h.1) (no_room_needed h.1)
  exact ⟨K,same_sector_seven l i j k a b m (r.cap h.1) e,e.1,e.2.1,x,y,z,i,j,k,w⟩

private lemma adjacent_seven (a : Margins p s D₀) (b : Margins q t D₀)
    (d : 4*(s+t) = D₀) (l : 2*D₀ < L) (u : D₀ ≤ 1/16) :
    Seven (band p s) (band q t) 0 D₀ := by
  have h : D₀ ∈ sector := ⟨by linarith [a.pos,b.pos],by linarith [L_pos]⟩
  obtain ⟨K,x,y,z,i,j,k,e,w⟩ := close_three h l u (band_room a (by linarith [b.pos]))
    (band_room b (by linarith [a.pos])) (no_room_needed h.1)
  exact ⟨K,next_sector_seven l i j k a b e,e.1,e.2.1,x,y,z,i,j,k,w⟩

lemma two_bands_fit (a : Margins P.coord s (4*(s+t))) (b : Margins Q.coord t (4*(s+t)))
    (l : 8*(s+t) < L) (u : 4*(s+t) ≤ 1/16) (m : s+t < |P.angle-Q.angle|) :
    ∃ K, ReuleauxHeptagon K ∧ TwoInserted K P Q s t := by
  have v : 2*(4*(s+t)) < L := by linarith
  have f := adjacent_seven a b rfl v u
  have g := adjacent_seven b a (by ring) v u
  have h (e : P.idx = Q.idx) : Seven (band P.coord s+band Q.coord t) 0 0 (4*(s+t)) := by
    rw [InteriorNormal.angle,InteriorNormal.angle,InteriorNormal.offset,InteriorNormal.offset,e,
      add_sub_add_left_eq_sub] at m
    rcases lt_abs.mp m with r|r
    · rw [add_comm]
      exact same_seven b a (by linarith) (by ring) v u
    exact same_seven a b (by linarith) rfl v u
  change Seven _ _ _ _
  rcases P with ⟨i,p,hp⟩
  rcases Q with ⟨j,q,hq⟩
  fin_cases i <;> fin_cases j <;> simp [InteriorNormal.part]
  · exact h rfl
  · exact f
  · exact g.cycle.cycle
  · exact g
  · exact (h rfl).cycle
  · exact f.cycle
  · exact f.cycle.cycle
  · exact g.cycle
  exact (h rfl).cycle.cycle

/-- Uniform in the relative lengths. Only the two sites are fixed. -/
theorem insert_two (m : P.angle ≠ Q.angle) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : ℝ, 0 < s → 0 < t → s+t < ε →
      ∃ K, ReuleauxHeptagon K ∧ TwoInserted K P Q s t := by
  have i := P.inside
  have j := Q.inside
  refine ⟨min (min (P.coord/5) ((L-P.coord)/5)) (min (min (Q.coord/5) ((L-Q.coord)/5))
    (min (L/8) (min (1/64) |P.angle-Q.angle|))),?_,?_⟩
  · have p := abs_pos.mpr (sub_ne_zero.mpr m)
    have a := i.1
    have b := j.1
    have c := sub_pos.mpr i.2
    have d := sub_pos.mpr j.2
    have := L_pos
    positivity
  intro s t hs ht h
  simp only [lt_min_iff] at h
  obtain ⟨⟨e,f⟩,⟨g,k⟩,r,v,w⟩ := h
  exact two_bands_fit ⟨hs,by linarith,by linarith⟩ ⟨ht,by linarith,by linarith⟩
    (by linarith) (by linarith) w

end Reuleaux
