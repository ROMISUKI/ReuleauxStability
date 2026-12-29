import Formalization.ReuleauxStability.RetainedKernel

/-! Finite joint fit for `tailgain`. `μ` is the strip kept to depth
`R*s`, and `α` is the extra part kept on that side beyond `R*s`.
The common nodal value moves by the difference of the two extra
weights divided by R. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set

structure RetainedSide (μ α : Measure ℝ) (s δ R : ℝ) : Prop where
  cap : μ ≤ box L
  dense : (1-δ/4)*s ≤ mass (core μ s)
  outer : E (outside μ s) ≤ δ*s^2
  extra : α ≤ box L
  beyond : ∀ᵐ y ∂α, R*s ≤ y
  size : W α ≤ s^3/6

variable {μ ν ξ α β : Measure ℝ} {s δ R x z : ℝ}

lemma RetainedSide.cost (m : RetainedSide μ α s δ R) (u : Window s δ) :
    E μ ≤ s^2/4+δ*s^2 := by
  have q : E (core μ s)+E (outside μ s) = E μ := by rw [E,E,E,← mul_add,core_add m.cap]
  exact q.symm.trans_le (add_le_add (core_cost m.cap u.small) m.outer)

private lemma small_extra (h : ν ≤ box L) (l : W ν ≤ s^3/6) (hx : x ∈ sector) :
    v ν x ≤ s^3/3 := by
  linarith only [v_bound h hx,mul_le_of_le_one_left (W_nonneg h) S_upper.le,l]

private lemma kept_major (h : μ ≤ box L) (hx : x ∈ sector) (p : s ∈ halfSector) :
    v μ x ≤ 2*a x*E μ + (1-a x+b x)*E (outside μ s)+S/3*s^3 := by
  have e : E (core μ s)+E (outside μ s) = E μ := by rw [E,E,E,← mul_add,core_add h]
  have i := (saving_core h hx p).trans
    ((le_add_of_nonneg_right (saving_nn (outside_cap h s) hx)).trans_eq (saving_split h s x))
  rw [saving,A] at i
  linarith only [i,congrArg (fun t => (1-a x+b x)*t) e]

private lemma retained_edge (u : Window s δ) (p : 1 < R)
    (m : RetainedSide μ α s δ R) (n : RetainedSide ξ β s δ R)
    (l : s^2/2-δ*s^2 ≤ E μ+E ξ) (hx : x ∈ sector) :
    |v (μ+α) x - (a x*(E μ-E ξ+(E α-E β)/R)+b x*farTrial s δ)| ≤
      E μ+E ξ-s^3/2+100*δ*s^3+(E α+E β)/R := by
  have r := u.pos
  have i := zero_lt_one.trans p
  have d := mul_le_mul_of_nonneg_right u.bound (sq_nonneg s)
  have y := mul_le_mul_of_nonneg_right u.size (sq_nonneg s)
  have e := mul_nonneg u.tol.le (pow_nonneg r.le 3)
  have f := div_nonneg (add_nonneg (E_nn m.extra) (E_nn n.extra)) i.le
  have j : (E α+E β)/R ≤ s^3 := by
    apply (div_le_self (add_nonneg (E_nn m.extra) (E_nn n.extra)) p.le).trans
    linarith only [m.size,n.size,E_le_W m.extra,E_le_W n.extra,pow_nonneg r.le 3]
  have z : |(E α-E β)/R| ≤ s^3 := by
    rw [abs_div,abs_of_pos i]
    apply le_trans _ j
    apply div_le_div_of_nonneg_right _ i.le
    rw [abs_le]
    constructor <;> linarith only [E_nn m.extra,E_nn n.extra]
  have h := m.cost u
  have g : E μ ≤ farTrial s δ := by linarith [u.rates.1,sq_nonneg s]
  rw [add_v m.cap m.extra,Pi.add_apply,abs_le]
  constructor
  · have a₁ : E μ-E ξ+(E α-E β)/R ≤ s^2/100 := by
      linarith only [l,h,d,y,(abs_le.mp z).2,sq_nonneg s]
    have b₁ := mul_le_of_le_one_left ((E_nn m.cap).trans g) (b_bounds hx).2
    linarith only [mul_le_mul_of_nonneg_left a₁ (a_bounds hx).1,b₁,u.rates.2.1,
      mul_le_of_le_one_left (by positivity : 0 ≤ s^2/100) (a_bounds hx).2,
      l,d,y,f,e,v_nonneg m.cap hx,v_nonneg m.extra hx,sq_nonneg s]
  rcases le_total x ((1-δ)*s) with t|t
  · have q := saving_early m.cap hx u.small u.tol (by linarith [u.bound]) t m.dense
    rw [saving,A] at q
    linarith only [q,small_extra m.extra m.size hx,mul_le_mul_of_nonneg_left g (b_bounds hx).1,
      mul_le_of_le_one_left (E_nn n.cap) (a_bounds hx).2,
      mul_le_mul_of_nonneg_left (abs_le.mp z).1 (a_bounds hx).1,
      mul_le_of_le_one_left (pow_nonneg r.le 3) (a_bounds hx).2,e,f,
      mul_le_mul_of_nonneg_right u.tiny (sq_nonneg s),pow_nonneg r.le 3]
  have v₀ : s^2/2-3*δ*s^2 ≤ E μ+E ξ-E (outside μ s)-(E α-E β)/R := by
    linarith only [l,m.outer,y,(abs_le.mp z).2]
  have h₀ : S*s^2/2-5*δ*s^2 ≤ farTrial s δ-E (outside μ s) := by
    unfold farTrial
    linarith only [m.outer,mul_le_of_le_one_left (mul_nonneg u.tol.le (sq_nonneg s)) S_upper.le]
  have w := u.retained_slope hx t v₀ h₀
  have a₀ := u.retained_rise m.extra m.beyond p m.size hx t
  have b₀ : 2*E α/R-(E α-E β)/R = (E α+E β)/R := by ring
  linarith only [w,a₀,b₀,kept_major m.cap hx u.small,e,congrArg (fun y => y*s^3) kappa_S]

theorem retained_fit (u : Window s δ) (p : 1 < R)
    (m : RetainedSide μ α s δ R) (n : RetainedSide ξ β s δ R)
    (l : s^2/2-δ*s^2 ≤ E μ+E ξ) (k : ν ≤ box L) (q : W ν ≤ s^3/6) :
    Fits (v (μ+α)) (v ν) (v (rev (ξ+β)))
      (E μ+E ξ-s^3/2+100*δ*s^3+(E α+E β)/R) := by
  refine ⟨E μ-E ξ+(E α-E β)/R,-farTrial s δ,farTrial s δ,?_,?_,?_⟩
  · intro x hx
    rw [mul_neg,sub_neg_eq_add]
    exact retained_edge u p m n l hx
  · intro x hx
    have i := mul_nonneg u.tol.le (sq_nonneg s)
    have r : 0 ≤ s^2/2-4*δ*s^2 := by
      linarith [mul_le_mul_of_nonneg_right u.bound (sq_nonneg s),sq_nonneg s]
    have j : A x*farTrial s δ ≤ s^2/2-4*δ*s^2 := by
      rw [farTrial,← mul_assoc,mul_comm (A x),A_cos]
      exact mul_le_of_le_one_left r (cos_le_one _)
    have z : 0 ≤ A x*farTrial s δ := mul_nonneg (A_nonneg hx) (mul_nonneg S_pos.le r)
    rw [show a x*(-farTrial s δ)-b x*farTrial s δ = -(A x*farTrial s δ) by unfold A; ring,
      sub_neg_eq_add,abs_of_nonneg (add_nonneg (v_nonneg k hx) z)]
    linarith only [l,small_extra k q hx,j,i,mul_le_mul_of_nonneg_right u.size (sq_nonneg s),
      mul_nonneg u.tol.le (pow_nonneg u.pos.le 3),
      div_nonneg (add_nonneg (E_nn m.extra) (E_nn n.extra)) (zero_lt_one.trans p).le]
  intro x hx
  have r := retained_edge u p n m (by linarith only [l]) (flip_mem hx)
  rw [a_flip,b_flip,add_comm (E ξ),add_comm (E β)] at r
  rw [rev_v,show a x*farTrial s δ-b x*(E μ-E ξ+(E α-E β)/R) =
    b x*(E ξ-E μ+(E β-E α)/R)+a x*farTrial s δ by ring]
  exact r

end Reuleaux
