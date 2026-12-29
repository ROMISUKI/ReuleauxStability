import Formalization.ReuleauxStability.Concentration
import Formalization.ReuleauxStability.FixedFit
import Formalization.ReuleauxStability.Realization

/-! Theorem 3.1: the intrinsic area ratio and concentration in any
small matched position. -/
noncomputable section
namespace Reuleaux
open Filter Real Set
open scoped Topology

def dispersion (K : Body) := spread (μ₀ K) (μ₁ K) (μ₂ K)

lemma actual_D {K : Body} (h : UnitWidth K) (n : Nodes K) :
    linearDist K = D (v (μ₀ K)) (v (μ₁ K)) (v (μ₂ K)) := by
  obtain ⟨a,b,c,_,u⟩ := green_representation h n
  exact (Realizes.identities ⟨h,n,u⟩ a b c).2.2.2

variable {ι : Type*} {F : Filter ι} {K : ι → Body}

theorem matched_limits
    (h : ∀ᶠ i in F, UnitWidth (K i) ∧ Nodes (K i) ∧ 0 < sectorMass (K i))
    (t : Tendsto (fun i => sectorMass (K i)) F (𝓝 0)) :
    Tendsto (fun i => excess (K i)/(S*sectorMass (K i))) F (𝓝 leading) ∧
    Tendsto (fun i => (d (K i)-linearDist (K i))/(S*sectorMass (K i))) F (𝓝 0) := by
  have s := S_pos
  constructor
  · have q : Tendsto (fun i => 28*√(sectorMass (K i))/S) F (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=(28:ℝ))).mul t.sqrt).div_const S
    have b := (tendsto_const_nhds (x:=leading)).sub q
    rw [sub_zero] at b
    apply b.squeeze' tendsto_const_nhds
    · filter_upwards [h] with i hi
      obtain ⟨w,n,p⟩ := hi
      obtain ⟨_,a,_,r⟩ := matched_slope w n
      rw [pow_succ _ 2,sq_sqrt p.le] at r
      rw [le_div_iff₀ (mul_pos s p),sub_mul,← mul_assoc,leading_mul,one_mul,
        ← mul_assoc,div_mul_cancel₀ _ s.ne']
      linarith
    · filter_upwards [h] with i hi
      obtain ⟨w,n,p⟩ := hi
      obtain ⟨_,a,q,_⟩ := matched_slope w n
      rw [div_le_iff₀ (mul_pos s p),← mul_assoc,leading_mul,one_mul]
      linarith
  · obtain ⟨C,p,b⟩ := fixed_linearization
    have l : Tendsto (fun i => C*(1+S)^2 * sectorMass (K i)/S) F (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=C*(1+S)^2)).mul t).div_const S
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_const_nhds.squeeze' l (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [h] with i hi
    obtain ⟨w,n,u⟩ := hi
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (mul_pos s u),div_le_iff₀ (mul_pos s u),
      ← mul_assoc,div_mul_cancel₀ _ s.ne']
    apply (b _ w n).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
      (matched_dist_bound w n) 2) p.le).trans_eq (by ring)

theorem matched_extremizers
    (h : ∀ᶠ i in F, UnitWidth (K i) ∧ Nodes (K i) ∧ 0 < sectorMass (K i))
    (t : Tendsto (fun i => sectorMass (K i)) F (𝓝 0)) :
    Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 leading) ↔
    Tendsto (fun i => dispersion (K i)) F (𝓝 0) := by
  have cap : ∀ᶠ i in F, μ₀ (K i) ≤ box L ∧ μ₁ (K i) ≤ box L ∧ μ₂ (K i) ≤ box L ∧
      0 < total (μ₀ (K i)) (μ₁ (K i)) (μ₂ (K i)) := by
    filter_upwards [h] with i hi
    obtain ⟨a,b,c,_⟩ := green_representation hi.1 hi.2.1
    exact ⟨a,b,c,by rw [total_eq]; exact mul_pos S_pos hi.2.2⟩
  obtain ⟨area,err⟩ := matched_limits h t
  let g := fun i => fitGap (μ₀ (K i)) (μ₁ (K i)) (μ₂ (K i)) /
    total (μ₀ (K i)) (μ₁ (K i)) (μ₂ (K i))
  have id : ∀ᶠ i in F, d (K i)/(S*sectorMass (K i)) + g i =
      1 + (d (K i)-linearDist (K i))/(S*sectorMass (K i)) := by
    filter_upwards [h] with i hi
    have e := actual_D hi.1 hi.2.1
    have u := mul_pos S_pos hi.2.2
    simp only [g,fitGap,total_eq,← e]
    rw [← sectorMass,← add_div,show d (K i)+(S*sectorMass (K i)-linearDist (K i)) =
      S*sectorMass (K i)+(d (K i)-linearDist (K i)) by ring,add_div,div_self u.ne']
  constructor
  · intro b
    have m := area.div b leading_pos.ne'
    rw [div_self leading_pos.ne'] at m
    have r : Tendsto (fun i => d (K i)/(S*sectorMass (K i))) F (𝓝 1) := by
      apply m.congr'
      filter_upwards [area.eventually (Ioi_mem_nhds leading_pos)] with i hi
      have u : excess (K i) ≠ 0 := by
        intro e
        change 0 < excess (K i)/(S*sectorMass (K i)) at hi
        simp [e] at hi
      exact div_div_div_cancel_left₀ _ _ u
    apply (fit_concentration cap).mp
    have v := ((tendsto_const_nhds (x:=(1:ℝ))).add err).sub r
    rw [add_zero,sub_self] at v
    exact v.congr' (id.mono fun i e => by change _ = g i; rw [← e]; ring)
  · intro b
    have m : Tendsto g F (𝓝 0) := (fit_concentration cap).mpr b
    have v := ((tendsto_const_nhds (x:=(1:ℝ))).add err).sub m
    rw [add_zero,sub_zero] at v
    have r : Tendsto (fun i => d (K i)/(S*sectorMass (K i))) F (𝓝 1) :=
      v.congr' (id.mono fun i e => by dsimp only; rw [← e]; ring)
    have u := area.div r one_ne_zero
    rw [div_one] at u
    exact u.congr' (h.mono fun _ hi => div_div_div_cancel_right₀ (mul_pos S_pos hi.2.2).ne' _ _)

theorem first_order_iff (K : ι → Body) (g : ι → Motion)
    (h : ∀ᶠ i in F, UnitWidth (K i) ∧ 0 < d (K i) ∧ Nodes (moved (K i) (g i)))
    (t : Tendsto (fun i => dist (moved (K i) (g i)) triangle) F (𝓝 0)) :
    Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 (2/√3)) ↔
    Tendsto (fun i => dispersion (moved (K i) (g i))) F (𝓝 0) := by
  let U := fun i => moved (K i) (g i)
  have a : ∀ᶠ i in F, UnitWidth (U i) ∧ Nodes (U i) ∧ 0 < sectorMass (U i) := by
    filter_upwards [h] with i hi
    obtain ⟨w,p,n⟩ := hi
    have b : UnitWidth (U i) := w.move _
    have e : d (U i) = d (K i) := orbit_invariant _ _ _
    have l := ((p.trans_eq e.symm).trans_le (d_le_dist _)).trans_le (matched_dist_bound b n)
    exact ⟨b,n,pos_of_mul_pos_right l (by linarith [S_pos])⟩
  have m : Tendsto (fun i => sectorMass (U i)) F (𝓝 0) := by
    have r := (tendsto_const_nhds (x:=π)).mul t
    rw [mul_zero] at r
    exact tendsto_const_nhds.squeeze' r (a.mono fun _ hi => hi.2.2.le)
      (a.mono fun _ hi => actual_mass_bound hi.1 hi.2.1)
  have e := matched_extremizers a m
  simpa only [U,moved_excess,d,orbit_invariant,leading] using e

theorem first_order_extremizers (K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
    (p : ∀ i, 0 < d (K i)) (t : Tendsto (fun i => d (K i)) atTop (𝓝 0)) :
    ∃ g : ℕ → Motion,
      (∀ᶠ i in atTop, Nodes (moved (K i) (g i)) ∧ dist (moved (K i) (g i)) triangle ≤ 245*d (K i)) ∧
      (Tendsto (fun i => excess (K i)/d (K i)) atTop (𝓝 (2/√3)) ↔
       Tendsto (fun i => dispersion (moved (K i) (g i))) atTop (𝓝 0)) := by
  have s : ∀ i, ∃ g : Motion, d (K i) ≤ L/48 → Nodes (moved (K i) g) ∧
      dist (moved (K i) g) triangle ≤ 245*d (K i) := by
    intro i
    by_cases e : d (K i) ≤ L/48
    · obtain ⟨g,_,_,_,_,n,b,_⟩ := small_matching (K i) e
      exact ⟨g,fun _ => ⟨n,b⟩⟩
    · exact ⟨IsometryEquiv.refl ℂ,fun u => (e u).elim⟩
  choose g hg using s
  have n := (t.eventually (Iio_mem_nhds (show 0 < L/48 by linarith [L_pos]))).mono
    fun i hi => hg i (le_of_lt hi)
  refine ⟨g,n,first_order_iff K g (n.mono fun i hi => ⟨h i,p i,hi.1⟩) ?_⟩
  have b := (tendsto_const_nhds (x:=(245:ℝ))).mul t
  rw [mul_zero] at b
  exact tendsto_const_nhds.squeeze' b (Eventually.of_forall fun _ => dist_nonneg)
    (n.mono fun _ hi => hi.2)

end Reuleaux
