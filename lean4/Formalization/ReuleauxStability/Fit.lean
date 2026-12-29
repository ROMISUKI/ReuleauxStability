import Formalization.ReuleauxStability.Tent

/-! The cyclic sine interpolation problem in the signed coordinates of §2.
The functions in sector order are `f,g,h`. The node common to `f` and `h`
is the origin in `f`, and the right endpoint in `h`. -/
noncomputable section
namespace Reuleaux
open Real Set

def Edge (f : ℝ → ℝ) (y z e : ℝ) : Prop :=
  ∀ x ∈ sector, |f x - (a x*y - b x*z)| ≤ e
def Fits (f g h : ℝ → ℝ) (e : ℝ) : Prop :=
  ∃ y z t : ℝ, Edge f y z e ∧ Edge g z t e ∧ Edge h t y e
def D (f g h : ℝ → ℝ) : ℝ := sInf {e | Fits f g h e}

variable {f g h f' g' h' : ℝ → ℝ} {y z t e d s : ℝ}

lemma Edge.nonneg (u : Edge f y z e) : 0 ≤ e := (abs_nonneg _).trans (u 0 zero_mem)
lemma Fits.nonneg (u : Fits f g h e) : 0 ≤ e := by
  obtain ⟨_,_,_,i,_⟩ := u
  exact i.nonneg
lemma Fits.bound (u : Fits f g h e) : D f g h ≤ e :=
  csInf_le ⟨0, fun _ (i : Fits _ _ _ _) => i.nonneg⟩ u
lemma Fits.lower (u : Fits f g h e) (b : ∀ r, Fits f g h r → d ≤ r) : d ≤ D f g h :=
  le_csInf ⟨e,u⟩ b
lemma Fits.rotate (u : Fits f g h e) : Fits g h f e := by
  obtain ⟨x,y,z,i,j,k⟩ := u
  exact ⟨y,z,x,j,k,i⟩
lemma Edge.add {y' z' : ℝ} (i : Edge f y z e) (j : Edge f' y' z' d) :
    Edge (f + f') (y+y') (z+z') (e+d) := by
  intro x hx
  rw [Pi.add_apply,show f x + f' x - (a x*(y+y')-b x*(z+z')) =
    (f x-(a x*y-b x*z))+(f' x-(a x*y'-b x*z')) by ring]
  exact (abs_add_le ..).trans (add_le_add (i _ hx) (j _ hx))
lemma Fits.add (u : Fits f g h e) (v : Fits f' g' h' d) :
    Fits (f+f') (g+g') (h+h') (e+d) := by
  obtain ⟨x,y,z,i,j,k⟩ := u
  obtain ⟨x',y',z',i',j',k'⟩ := v
  exact ⟨x+x',y+y',z+z',i.add i',j.add j',k.add k'⟩

lemma edge_zero_a (he : 0 ≤ e) : Edge 0 (-e) 0 e := by
  intro x hx
  obtain ⟨hl,hr⟩ := a_bounds hx
  simpa [abs_of_nonneg (mul_nonneg hl he)] using
    (show |a x*e| ≤ e by rw [abs_of_nonneg (mul_nonneg hl he)]
                         exact mul_le_of_le_one_left he hr)

lemma edge_zero_b (he : 0 ≤ e) : Edge 0 0 e e := by
  intro x hx
  obtain ⟨hl,hr⟩ := b_bounds hx
  simpa using (show |b x*e| ≤ e by rw [abs_of_nonneg (mul_nonneg hl he)]
                                   exact mul_le_of_le_one_left he hr)

lemma local_fit (u : ∀ x ∈ sector, |f x - A x*e| ≤ e) : Fits f 0 0 e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (u 0 zero_mem)
  refine ⟨e,-e,0,?_,edge_zero_a he,edge_zero_b he⟩
  intro x hx
  simpa [A,add_mul] using u x hx

lemma single_fit (hs : s ∈ sector) : Fits (fun x => G x s) 0 0 (S*w s) :=
  local_fit (fun _ hx => G_residual hs hx)

theorem single_kernel (hs : s ∈ sector) : D (fun x => G x s) 0 0 = S*w s := by
  have u := single_fit hs
  refine le_antisymm u.bound (u.lower ?_)
  rintro e ⟨y,z,t,i,j,k⟩
  have hy : |y| ≤ e := by simpa using k L L_mem
  have hz : |z| ≤ e := by simpa using j 0 zero_mem
  have b₁ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (a_bounds hs).1
  have b₂ := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 (b_bounds hs).1
  have b₃ := (abs_le.mp (i s hs)).2
  dsimp only at b₃
  rw [G_diag] at b₃
  apply le_of_mul_le_mul_right _ (show 0 < 1+A s by linarith [A_nonneg hs])
  unfold A at *
  linarith

lemma Fits.midpoint (u : Fits f g h e) : f (L/2)+g (L/2)+h (L/2) ≤ 3*e := by
  obtain ⟨x,y,z,i,j,k⟩ := u
  have a₁ := (abs_le.mp (i _ half_mem)).2
  have a₂ := (abs_le.mp (j _ half_mem)).2
  have a₃ := (abs_le.mp (k _ half_mem)).2
  rw [a_half,b_half] at a₁ a₂ a₃
  linarith

lemma Fits.common_depth (u : Fits f g h e) (hg : 0 ≤ g (L/2)) (hs : s ∈ sector) :
    f s + h (L-s) ≤ 2*(1+sin s)*e := by
  obtain ⟨x,y,z,i,j,k⟩ := u
  have a₁ := (abs_le.mp (i _ hs)).2
  have a₂ := (abs_le.mp (j _ half_mem)).2
  have a₃ := (abs_le.mp (k _ (flip_mem hs))).2
  rw [a_half,b_half] at a₂
  rw [a_flip,b_flip] at a₃
  have le : z-y ≤ 2*S*e := by
    have hS := S_pos
    field_simp at a₂
    nlinarith only [a₂,mul_nonneg S_pos.le hg]
  rw [sin_b]
  linarith only [a₁,a₃,mul_le_mul_of_nonneg_left le (b_bounds hs).1]

theorem common_depth (u : Fits f g h e) (hg : 0 ≤ g (L/2)) (hs : s ∈ sector) :
    f s + h (L-s) ≤ 2*(1+sin s)*D f g h := by
  have pos : 0 < 2*(1+sin s) := by linarith [sin_nonneg hs]
  rw [mul_comm,← div_le_iff₀ pos]
  apply u.lower
  intro d w
  rw [div_le_iff₀ pos,mul_comm]
  exact w.common_depth hg hs

theorem threefold_exact (m : ∀ x ∈ sector, |f x| ≤ f (L/2)) :
    D f f f = f (L/2) := by
  have i : Edge f 0 0 (f (L/2)) := by simpa [Edge] using m
  have u : Fits f f f (f (L/2)) := ⟨0,0,0,i,i,i⟩
  exact le_antisymm u.bound (u.lower (fun r v => by linarith [v.midpoint]))

end Reuleaux
