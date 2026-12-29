import Formalization.ReuleauxStability.InradiusKernel

/-! §7, equation (radius). Equalizing the supports in the three
midpoint directions gives a center and a uniform quadratic error bound. -/
noncomputable section
namespace Reuleaux
open Real Set Metric
open scoped RealInnerProductSpace

def midpointMean (K : Body) :=
  (v (μ₀ K) (L/2) + v (μ₁ K) (L/2) + v (μ₂ K) (L/2))/3

variable {K : Body} {r : ℝ} {p : ℂ}

lemma strip_support (h : UnitWidth K) (p : ℂ) (x : ℝ) :
    angular K (x+π)-harmonic p (x+π) = 1-(angular K x-harmonic p x) := by
  rw [h.angular_pi,harmonic,normal_pi,inner_neg_left,harmonic]
  ring

lemma midpoint_center {a b c m : ℝ} (ha : a ∈ Icc 0 (2*m))
    (hb : b ∈ Icc 0 (2*m)) (hc : c ∈ Icc 0 (2*m)) :
    let u := (a+b+c)/3
    u ≤ 2*m ∧ ∃ p : ℂ, ‖p‖ ≤ 8*m ∧ harmonic p (0+L/2) = a-u ∧
      harmonic (-p) (L+L/2) = b-u ∧ harmonic p (2*L+L/2) = c-u := by
  let u := (a+b+c)/3
  have lo : 0 ≤ u := by unfold u; linarith [ha.1,hb.1,hc.1]
  have hi : u ≤ 2*m := by unfold u; linarith [ha.2,hb.2,hc.2]
  let q := translator (a-u) (u-b)
  let p := normal (L/2)*q
  have i : harmonic p (0+L/2) = a-u := (harmonic_turn q _ _).trans (translator_zero ..)
  have j : harmonic p (L+L/2) = u-b := (harmonic_turn q _ _).trans (translator_L ..)
  refine ⟨hi,p,?_,i,?_,?_⟩
  · rw [show p = normal (L/2)*q from rfl,norm_mul,normal_norm,one_mul]
    apply (translator_bound _ _).trans
    have s : |a-u| ≤ 2*m := abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have t : |u-b| ≤ 2*m := abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩
    linarith
  · rw [harmonic,inner_neg_right,← harmonic,j,neg_sub]
  · rw [zero_add] at i
    rw [harmonic_relation,j,i]
    unfold u
    ring

lemma support_triple (h : UnitWidth K) (n : Nodes K) (x : ℝ) (hx : x ∈ sector) :
    angular K x = H x+v (μ₀ K) x ∧
    angular K (L+x) = 1-(H x+v (μ₁ K) x) ∧
    angular K (2*L+x) = H x+v (μ₂ K) x := by
  obtain ⟨_,_,_,_,i,j,k⟩ := green_representation h n
  rw [i hx,j hx,k hx,f₀,f₁,f₂,add_comm L x,H_shift,add_comm (2*L) x,H_period x]
  constructor
  · ring
  constructor <;> ring

lemma disk_midpoint_upper (h : UnitWidth K) (n : Nodes K) :
    H (L/2)+midpointMean K ∈ upperBounds (diskRadii K) := by
  rintro r ⟨hr,p,b⟩
  have a := (inball_iff_support hr).mp b
  obtain ⟨i,j,k⟩ := support_triple h n _ half_mem
  have y := a (L+L/2+π)
  rw [strip_support h,j] at y
  have z := a (2*L+L/2)
  rw [k,harmonic_relation] at z
  unfold midpointMean
  linarith only [a (L/2),i,y,z]

lemma disk_midpoint_lower (h : UnitWidth K) (n : Nodes K) :
    H (L/2)+midpointMean K-1024*sectorMass K^2 ≤ inradius K := by
  let r := H (L/2)+midpointMean K-1024*sectorMass K^2
  have bd : BddAbove (diskRadii K) := ⟨_,disk_midpoint_upper h n⟩
  rcases le_total r 0 with l|l
  · exact l.trans (le_csSup bd (disk_zero K))
  obtain ⟨a,b,c,_⟩ := green_representation h n
  have i : W (μ₀ K) ≤ sectorMass K := by
    unfold sectorMass M; linarith [W_nonneg b,W_nonneg c]
  have j : W (μ₁ K) ≤ sectorMass K := by
    unfold sectorMass M; linarith [W_nonneg a,W_nonneg c]
  have k : W (μ₂ K) ≤ sectorMass K := by
    unfold sectorMass M; linarith [W_nonneg a,W_nonneg b]
  obtain ⟨u,p,t,e,f,g⟩ := midpoint_center (small_v a i half_mem)
    (small_v b j half_mem) (small_v c k half_mem)
  let P := fun x => angular K x-harmonic p x ∈ Icc r (1-r)
  have per : Function.Periodic P π := by
    intro x
    dsimp only [P]
    rw [strip_support h,mem_Icc,mem_Icc]
    exact propext ⟨fun ⟨v,w⟩ => ⟨by linarith,by linarith⟩,
      fun ⟨v,w⟩ => ⟨by linarith,by linarith⟩⟩
  refine le_csSup bd ⟨l,p,(inball_iff_support l).mpr (fun x => (three_sectors per ?_ ?_ ?_ x).1)⟩
  · intro x hx
    have w := inball_sector a i t u e hx
    rw [zero_add] at w
    unfold P
    rwa [(support_triple h n x hx).1]
  · intro x hx
    have w := inball_sector b j (show ‖-p‖ ≤ 8*sectorMass K by rwa [norm_neg]) u f hx
    change H x+v (μ₁ K) x-harmonic (-p) (L+x) ∈ Icc r (1-r) at w
    rw [harmonic,inner_neg_right,← harmonic] at w
    unfold P
    rw [(support_triple h n x hx).2.1]
    exact ⟨by linarith [w.2],by linarith [w.1]⟩
  · intro x hx
    unfold P
    rw [(support_triple h n x hx).2.2]
    exact inball_sector c k t u g hx

theorem inradius_bounds (h : UnitWidth K) (n : Nodes K) :
    inradius K ∈ Icc (H (L/2)+midpointMean K-1024*sectorMass K^2)
      (H (L/2)+midpointMean K) :=
  ⟨disk_midpoint_lower h n,csSup_le ⟨_,disk_zero K⟩ (disk_midpoint_upper h n)⟩

theorem triangle_inradius : inradius triangle = H (L/2) := by
  have a := actual_mass_bound triangle_width triangle_nodes
  rw [dist_self,mul_zero] at a
  have b : sectorMass triangle = 0 := le_antisymm a (sectorMass_nonneg triangle_width)
  obtain ⟨_,_,_,_,i,j,k⟩ := green_representation triangle_width triangle_nodes
  have z : midpointMean triangle = 0 := by
    rw [midpointMean,i half_mem,j half_mem,k half_mem,f₀,f₁,f₂,H]
    ring
  simpa only [b,z,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Icc_self,
    mem_singleton_iff] using inradius_bounds triangle_width triangle_nodes

theorem inradius_expansion (h : UnitWidth K) (n : Nodes K) :
    |inradius K-inradius triangle-midpointMean K| ≤ 1024*sectorMass K^2 := by
  rw [triangle_inradius]
  obtain ⟨i,j⟩ := inradius_bounds h n
  exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (sectorMass K)]⟩

end Reuleaux
