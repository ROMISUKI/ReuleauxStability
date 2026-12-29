import Formalization.ReuleauxStability.Invisible

/-! Boundary arcs for the example with an additional middle interval.
On the first half-turn the four intervals of stationary contact are
separated by three unit-circle arcs. The opposite half-turn exchanges
the two types of interval. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

def ReuleauxHeptagon (K : Body) := UnitWidth K ∧
  ∃ a b c d e f g : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ g < a+π ∧
    Trace K a b 0 ∧ Trace K b c 1 ∧ Trace K c d 0 ∧ Trace K d e 1 ∧
    Trace K e f 0 ∧ Trace K f g 1 ∧ Trace K g (a+π) 0

variable {K : Body} {u v' s t z c : ℝ}

/-- Local sine and cosine representation, also used for the §3 heptagons. -/
def Piece (f : ℝ → ℝ) (u v' r : ℝ) :=
  ∃ a b : ℝ, ∀ x ∈ Icc u v', f x = a*cos x+b*sin x+r

lemma before_piece (p : t ∈ sector) (i : 0 ≤ u) (j : v' ≤ t) :
    Piece (v (box t)) u v' (-1) := by
  refine ⟨1,sin t-kappa*capHeight t,fun x h => ?_⟩
  rw [box_before p ⟨i.trans h.1,h.2.trans (j.trans p.2)⟩ (h.2.trans j),
    show capHeight x=1-cos x from rfl]
  ring

lemma after_piece (p : t ∈ sector) (i : t ≤ u) :
    Piece (v (box t)) u v' 0 := by
  refine ⟨capHeight t,-kappa*capHeight t,fun x h => ?_⟩
  rw [box_after p (i.trans h.1),a_formula]; ring

lemma flip_piece {r : ℝ} (p : Piece (v (box t)) (L-v') (L-u) r) :
    Piece (fun x => v (box t) (L-x)) u v' r := by
  obtain ⟨a,b,e⟩ := p
  refine ⟨a*cos L+b*sin L,a*sin L-b*cos L,fun x h => ?_⟩
  dsimp only
  rw [e _ ⟨sub_le_sub_left h.2 _,sub_le_sub_left h.1 _⟩,cos_sub,sin_sub]; ring

private lemma middle_piece {r₁ r₂ r₃ r₄ r : ℝ} (k : UnitWidth K)
    (b : t ∈ halfSector) (p : z ∈ halfSector)
    (e : EqOn (v (ends t+middle z)) (f₁ K) sector)
    (i : 0 ≤ u) (j : v' ≤ L) (l : u ≤ v')
    (e₁ : Piece (v (box t)) u v' r₁)
    (e₂ : Piece (fun x => v (box t) (L-x)) u v' r₂)
    (e₃ : Piece (v (box (L/2+z))) u v' r₃)
    (e₄ : Piece (v (box (L/2-z))) u v' r₄)
    (y : r = -r₁-r₂-r₃+r₄) : Trace K (L+u) (L+v') r := by
  obtain ⟨a₁,b₁,q₁⟩ := e₁
  obtain ⟨a₂,b₂,q₂⟩ := e₂
  dsimp only at q₂
  obtain ⟨a₃,b₃,q₃⟩ := e₃
  obtain ⟨a₄,b₄,q₄⟩ := e₄
  have a : L/2-z ∈ sector := ⟨by linarith [p.2],by linarith [p.1,L_pos]⟩
  have d : L/2+z ∈ sector := ⟨by linarith [p.1,L_pos],by linarith [p.2]⟩
  apply trace_closed k l
  refine ⟨1/2-a₁-a₂-a₃+a₄,kappa/2-b₁-b₂-b₃+b₄,fun x hx => ?_⟩
  have m : x ∈ sector := ⟨i.trans hx.1,hx.2.trans j⟩
  have w := e m
  rw [add_v (ends_cap b.2) (show middle z ≤ box L from band_cap p.2),Pi.add_apply,
    ends_value (half_sector b),middle,inserted_value a d p.1,q₁ x hx,q₂ x hx,q₃ x hx,q₄ x hx,
    f₁,add_comm L x,H_shift,H_basis m] at w
  rw [add_comm L x]
  linarith only [w,y]

lemma middle_five (k : UnitWidth K) (b : t ∈ halfSector) (p : z ∈ halfSector)
    (w : t+z < L/2) (e : EqOn (v (ends t+middle z)) (f₁ K) sector) :
    Trace K L (L+t) 1 ∧ Trace K (L+t) (L+(L/2-z)) 0 ∧
    Trace K (L+(L/2-z)) (L+(L/2+z)) 1 ∧ Trace K (L+(L/2+z)) (2*L-t) 0 ∧
    Trace K (2*L-t) (2*L) 1 := by
  have a : L/2-z ∈ sector := ⟨by linarith [p.2],by linarith [p.1,L_pos]⟩
  have d : L/2+z ∈ sector := ⟨by linarith [p.1,L_pos],by linarith [p.2]⟩
  have q := half_sector b
  have t₀ := b.1
  have z₀ := p.1
  have i := b.2
  have j := p.2
  have l := L_pos
  rw [show 2*L-t=L+(L-t) by ring,show 2*L=L+L by ring]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [add_zero] using middle_piece (u:=0) (v':=t) (r:=1) k b p e le_rfl q.2 t₀
      (before_piece q le_rfl le_rfl) (flip_piece (after_piece q (by linarith)))
      (before_piece d le_rfl (by linarith)) (before_piece a le_rfl (by linarith)) (by norm_num)
  · exact middle_piece k b p e t₀ a.2 (by linarith) (after_piece q le_rfl)
      (flip_piece (after_piece q (by linarith))) (before_piece d t₀ (by linarith))
      (before_piece a t₀ le_rfl) (by norm_num)
  · exact middle_piece k b p e a.1 d.2 (by linarith) (after_piece q (by linarith))
      (flip_piece (after_piece q (by linarith))) (before_piece d a.1 le_rfl)
      (after_piece a le_rfl) (by norm_num)
  · exact middle_piece k b p e d.1 (flip_mem q).2 (by linarith) (after_piece q (by linarith))
      (flip_piece (after_piece q (by linarith))) (after_piece d le_rfl)
      (after_piece a (by linarith)) (by norm_num)
  · exact middle_piece k b p e (flip_mem q).1 le_rfl (flip_mem q).2 (after_piece q (by linarith))
      (flip_piece (before_piece q (by linarith) (by linarith)))
      (after_piece d (by linarith)) (after_piece a (by linarith)) (by norm_num)

lemma heptagon_of_strips (hs : s ∈ innerSector) (ht : t ∈ halfSector) (p : z ∈ halfSector)
    (w : t+z < L/2) (a : 0 < z)
    (e : Realizes K (box s) (ends t+middle z) (rev (box s))) : ReuleauxHeptagon K := by
  obtain ⟨k,_,u,v',y⟩ := e
  have h := Ioo_subset_Icc_self hs
  have l : ∀ x ∈ sector, angular K (0+x) = 0+(1-2*0)*(H x+v (twoEnds s 0) x) := by
    intro x hx
    have i : twoEnds s 0 = box s := by simp [twoEnds,rightStrip]
    rw [i,u hx,f₀,zero_add]; ring
  have r : ∀ x ∈ sector, angular K (2*L+x) = 0+(1-2*0)*(H x+v (twoEnds 0 s) x) := by
    intro x hx
    have i : twoEnds 0 s = rev (box s) := by rw [rev_right_strip h]; simp [twoEnds,box]
    rw [i,y hx,f₂,add_comm (2*L) x,H_period x]; ring
  obtain ⟨i,j,_⟩ := ends_trace k h zero_mem (by linarith [h.2]) l
  obtain ⟨_,m,n⟩ := ends_trace k zero_mem h (by linarith [h.2]) r
  obtain ⟨b,d,f,g,o⟩ := middle_five k ht p w v'
  simp only [zero_add,sub_zero,add_zero,show 2*L+(L-s)=π-s by unfold L; ring,
    show 2*L+L=π by unfold L; ring] at i j m n
  have u₀ := ht.1
  have e₀ : π=3*L := by unfold L; ring
  refine ⟨k,0,s,L+t,L+(L/2-z),L+(L/2+z),2*L-t,π-s,hs.1,
    by linarith [hs.2],by linarith,by linarith,by linarith,by linarith [hs.2],
    by linarith [hs.1],i,j.join b h.2 (by linarith),d,f,g,
    o.join m (by linarith) (by linarith [hs.2]),?_⟩
  rwa [zero_add]

theorem invisible_heptagon (p : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ReuleauxHeptagon (invisibleBody c s) := by
  filter_upwards [invisible_data p,Ioo_mem_nhdsGT L_pos] with s h hs
  exact heptagon_of_strips hs h.inside h.mid (by linarith [h.room,h.length.1.2])
    (half_pos (mul_pos p (pow_pos hs.1 3))) h.realizes

end Reuleaux
