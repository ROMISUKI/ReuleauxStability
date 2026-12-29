import Formalization.ReuleauxStability.Matching
import Formalization.ReuleauxStability.Tangent

/-! Lemma 2.1, linearization. The infimum defining `D` is over arbitrary
three signed nodal values. Bounds on the true Hausdorff minimum use
explicit rigid competitors, with no assumption of a minimizing linear fit. -/
noncomputable section
namespace Reuleaux
open Set Real
open scoped RealInnerProductSpace

def f₀ (K : Body) (x : ℝ) := angular K x - H x
def f₁ (K : Body) (x : ℝ) := -(angular K (L+x) - H (L+x))
def f₂ (K : Body) (x : ℝ) := angular K (2*L+x) - H (2*L+x)
def linearDist (K : Body) := D (f₀ K) (f₁ K) (f₂ K)

theorem nodal_parameters (y z t : ℝ) :
    ∃ φ : ℝ, ∃ p : ℂ, tangent φ p 0 = y ∧ -tangent φ p L = z ∧
      tangent φ p (2*L) = t ∧ -(3*slopeUnit)*φ = y+z+t := by
  let φ := (y+z+t)/(-(3*slopeUnit))
  have e : -(3*slopeUnit)*φ = y+z+t :=
    mul_div_cancel₀ _ (neg_ne_zero.mpr (mul_pos (by norm_num) slopeUnit_pos).ne')
  refine ⟨φ,translator (y+φ*slopeUnit) (-z-φ*slopeUnit),?_,?_,?_,e⟩
  · rw [tangent,translator_zero,H_deriv_zero]; ring
  · rw [tangent,translator_L,H_deriv_L]; ring
  · rw [tangent,translator_twoL,H_deriv_twoL]; linarith

variable {K : Body} {e φ : ℝ} {p : ℂ}

lemma tangent_edges (K : Body) (φ : ℝ) (p : ℂ) (e : ℝ) :
    let y := tangent φ p 0
    let z := -tangent φ p L
    let t := tangent φ p (2*L)
    (Edge (f₀ K) y z e ∧ Edge (f₁ K) z t e ∧ Edge (f₂ K) t y e) ↔
      ∀ x ∈ Icc 0 π, |angular K x - H x - tangent φ p x| ≤ e := by
  have one : Edge (f₀ K) (tangent φ p 0) (-tangent φ p L) e ↔
      ∀ x ∈ sector, |angular K x - H x - tangent φ p x| ≤ e := by
    unfold Edge
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have id := tangent_interp φ p (z:=0) hx (Or.inl rfl)
    rw [zero_add,zero_add] at id
    rw [f₀,id,mul_neg,sub_neg_eq_add]
  have two : Edge (f₁ K) (-tangent φ p L) (tangent φ p (2*L)) e ↔
      ∀ x ∈ sector, |angular K (L+x) - H (L+x) - tangent φ p (L+x)| ≤ e := by
    unfold Edge
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have id := tangent_interp φ p (z:=L) hx (Or.inr (Or.inl rfl))
    rw [← two_mul L] at id
    rw [f₁,show a x * -tangent φ p L - b x*tangent φ p (2*L) = -tangent φ p (L+x)
      by rw [id]; ring,neg_sub_neg,abs_sub_comm]
  have three : Edge (f₂ K) (tangent φ p (2*L)) (tangent φ p 0) e ↔
      ∀ x ∈ sector, |angular K (2*L+x) - H (2*L+x) - tangent φ p (2*L+x)| ≤ e := by
    unfold Edge
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have id := tangent_interp φ p (z:=2*L) hx (Or.inr (Or.inr rfl))
    rw [show 2*L+L=0+π by unfold L; ring,tangent_pi,mul_neg,← sub_eq_add_neg] at id
    rw [f₂,id]
  dsimp only
  rw [one,two,three]
  have eπ : π = 3*L := by unfold L; ring
  constructor
  · rintro ⟨a,b,c⟩ x ⟨hx,hy⟩
    rcases le_total x L with l|l
    · exact a x ⟨hx,l⟩
    rcases le_total x (2*L) with u|u
    · simpa using b (x-L) ⟨by linarith,by linarith⟩
    · simpa using c (x-2*L) ⟨by linarith,by linarith⟩
  · intro h
    refine ⟨fun x hx => h _ ⟨hx.1,by linarith [hx.2,L_pos]⟩,?_,?_⟩
    · exact fun x hx => h _ ⟨by linarith [hx.1,L_pos],by linarith [hx.2,L_pos]⟩
    · exact fun x hx => h _ ⟨by linarith [hx.1,L_pos],by linarith [hx.2]⟩

lemma tangent_fit (b : ∀ x, |angular K x-H x-tangent φ p x| ≤ e) :
    Fits (f₀ K) (f₁ K) (f₂ K) e :=
  ⟨_,_,_,(tangent_edges K φ p e).mpr (fun x _ => b x)⟩

lemma node_bounds (n : Nodes K) {y z t : ℝ}
    (u : Edge (f₀ K) y z e) (v : Edge (f₁ K) z t e) (w : Edge (f₂ K) t y e) :
    |y| ≤ e ∧ |z| ≤ e ∧ |t| ≤ e := by
  have l : H L = 1/2 := by have b := H_shift 0; rw [zero_add,H_zero] at b; linarith
  have t' : H (2*L) = 1/2 := by simpa only [zero_add,H_zero] using H_period 0
  exact ⟨by simpa [f₀,n.1,H_zero] using u _ zero_mem,
    by simpa [f₁,n.2.1,l] using v _ zero_mem,
    by simpa [f₂,n.2.2,t'] using w _ zero_mem⟩

lemma fit_tangent (h : UnitWidth K) (n : Nodes K) (b : Fits (f₀ K) (f₁ K) (f₂ K) e) :
    ∃ φ : ℝ, ∃ p : ℂ, |φ| ≤ 4*e ∧ ∀ x, |angular K x-H x-tangent φ p x| ≤ e := by
  obtain ⟨y,z,t,u,v,w⟩ := b
  obtain ⟨a₁,a₂,a₃⟩ := node_bounds n u v w
  obtain ⟨φ,p,i,j,k,m⟩ := nodal_parameters y z t
  have s := congrArg abs m
  rw [abs_mul,abs_neg,abs_of_pos (mul_pos (by norm_num) slopeUnit_pos)] at s
  have a : |y+z+t| ≤ e+e+e := (abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add a₁ a₂)) a₃)
  refine ⟨φ,p,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right slopeUnit_lower (abs_nonneg φ)]
  · have le := (tangent_edges K φ p e).mp (by rw [i,j,k]; exact ⟨u,v,w⟩)
    have per : Function.Periodic (fun x => |angular K x-H x-tangent φ p x|) π := by
      intro x
      dsimp only
      have h₀ : H (x+π) = 1-H x := triangle_width.angular_pi x
      rw [h.angular_pi,h₀,tangent_pi,show 1-angular K x-(1-H x)- -tangent φ p x =
        -(angular K x-H x-tangent φ p x) by ring,abs_neg]
    intro x
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x 0
    rw [zero_add] at hm
    exact (per.sub_zsmul_eq m).symm.trans_le (le _ (Ico_subset_Icc_self hm))

theorem linearization :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Body, UnitWidth K → d K ≤ L/48 →
      ∃ g : Motion, Nodes (moved K g) ∧ dist (moved K g) triangle ≤ 245*d K ∧
        |d K - linearDist (moved K g)| ≤ C*d K^2 := by
  obtain ⟨C,hC,rem⟩ := tangent_remainder
  refine ⟨576*C,by positivity,?_⟩
  intro K h small
  obtain ⟨g,φ,p,hφ,_,n,hs,hb⟩ := small_matching K small
  let U := moved K g
  have hd : 0 ≤ d K := hb ▸ dist_nonneg
  have eq : d U = d K := orbit_invariant K triangle g
  have e : C*φ^2 ≤ 576*C*d K^2 := by
    have q := pow_le_pow_left₀ (abs_nonneg φ) hφ 2
    rw [sq_abs] at q
    linarith only [mul_le_mul_of_nonneg_left q hC.le]
  have b : Fits (f₀ U) (f₁ U) (f₂ U) (d K + 576*C*d K^2) := by
    apply tangent_fit (φ:=φ) (p:=p)
    intro x
    have a := (hausdorff_angular U (moved triangle (place φ p)) hd).mp hb.le x
    obtain ⟨l,r⟩ := abs_le.mp a
    obtain ⟨l',r'⟩ := abs_le.mp (rem φ p x)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨g,n,hs,abs_le.mpr ⟨?_,?_⟩⟩
  · change _ ≤ d K - D (f₀ U) (f₁ U) (f₂ U)
    linarith [b.bound]
  · rw [sub_le_comm]
    apply b.lower
    intro r u
    rcases le_total (d K) r with l|l
    · exact (sub_le_self _ (by positivity)).trans l
    obtain ⟨θ,q,hθ,le⟩ := fit_tangent (h.move g) n u
    have e' : C*θ^2 ≤ 576*C*d K^2 := by
      have a := pow_le_pow_left₀ (abs_nonneg θ) (hθ.trans
        (show 4*r ≤ 24*d K by linarith)) 2
      rw [sq_abs] at a
      linarith only [mul_le_mul_of_nonneg_left a hC.le]
    have test : dist U (moved triangle (place θ q)) ≤ r+C*θ^2 := by
      have hr := u.nonneg
      rw [hausdorff_angular _ _ (by positivity)]
      intro x
      obtain ⟨a,b⟩ := abs_le.mp (le x)
      obtain ⟨c,d⟩ := abs_le.mp (rem θ q x)
      change |angular (moved K g) x - _| ≤ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have v : d U ≤ r+C*θ^2 := (orbit_le triangle U (place θ q)).trans test
    linarith

end Reuleaux
