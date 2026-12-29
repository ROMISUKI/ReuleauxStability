import Formalization.ReuleauxStability.UpperSharp

/-! Linearization at a prescribed reference. Comparing three equally
spaced normals cancels the translation, and comparison across the
bisector of two switch directions bounds the angle of a closest copy. -/
noncomputable section
namespace Reuleaux
open Real Set
open scoped RealInnerProductSpace

lemma H_mirror (x : ℝ) : H (L-x) = H x := by
  have p : Function.Periodic (fun t => H (L-t) = H t) L := by
    intro t
    dsimp only
    rw [H_shift,show L-(t+L) = -t by ring,show L-t = -t+L by ring,H_shift]
    exact propext ⟨fun h => by linarith,fun h => by linarith⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico L_pos x 0
  rw [zero_add] at hn
  apply (p.sub_zsmul_eq (x:=x) n).mp
  have e := Ico_subset_Icc_self hn
  rw [H_weight (flip_mem e),A_flip,H_weight e]

theorem copies (g : Motion) :
    ∃ φ ∈ Icc (-L) L, moved triangle g = moved triangle (place φ (g 0)) := by
  have m : ∃ θ : ℝ, ∀ x, supp triangle (g.toRealLinearIsometryEquiv.symm (normal x)) = H (x+θ) := by
    obtain ⟨α,q|q⟩ := mapped_angles g.toRealLinearIsometryEquiv.symm
    · exact ⟨α,fun x => by rw [q,add_comm]; rfl⟩
    · refine ⟨L-α,fun x => ?_⟩
      rw [q,show x+(L-α)=L-(α-x) by ring,H_mirror]; rfl
  obtain ⟨θ,h⟩ := m
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*L by linarith [L_pos]) θ (-L)
  rw [show -L+2*L=L by ring] at hn
  refine ⟨_,Ico_subset_Icc_self hn,angular_ext fun x => ?_⟩
  rw [place_support,angular,moved_supp,h]
  change _ = H _ + _
  rw [← add_sub_assoc,H_period.sub_zsmul_eq]

lemma harmonic_sum (p : ℂ) (x : ℝ) :
    harmonic p x - harmonic p (x+L) + harmonic p (x+2*L) = 0 := by
  rw [harmonic,harmonic,harmonic,← inner_sub_left,← inner_add_left,
    normal_add,normal_add,twoL,mul_sub,mul_one]
  simp

lemma rotation_error (φ : ℝ) (p : ℂ) (x : ℝ) :
    |H (x+φ)-H x| ≤ dist (moved triangle (place φ p)) triangle := by
  let r := dist (moved triangle (place φ p)) triangle
  have b : ∀ t, |H (t+φ)+harmonic p t-H t| ≤ r := by
    intro t
    have e := (hausdorff_angular (moved triangle (place φ p)) triangle dist_nonneg).mp le_rfl t
    rw [place_support] at e
    exact e
  have v := b (x+L)
  have w := b (x+2*L)
  rw [add_right_comm x L,H_shift,H_shift] at v
  rw [add_right_comm x (2*L),H_period _,H_period x] at w
  obtain ⟨i,j⟩ := abs_le.mp (b x)
  obtain ⟨k,l⟩ := abs_le.mp v
  obtain ⟨m,n⟩ := abs_le.mp w
  change _ ≤ r
  exact abs_le.mpr ⟨by linarith [harmonic_sum p x],by linarith [harmonic_sum p x]⟩

lemma angle_control {φ : ℝ} (p : ℂ) (h : φ ∈ Icc (-L) L) :
    |φ| ≤ 24*dist (moved triangle (place φ p)) triangle := by
  have hl : |φ| ≤ L := abs_le.mpr h
  have hs : |φ|/2 ∈ sector := ⟨by positivity,by linarith [L_pos]⟩
  have w := (weight_comparable hs).1
  rw [min_eq_left (by linarith)] at w
  have b := rotation_error φ p (-φ/2)
  rw [show -φ/2+φ=φ/2 by ring,neg_div] at b
  have q : |H (|φ|/2)-H (-(|φ|/2))| ≤ dist (moved triangle (place φ p)) triangle := by
    rcases abs_choice φ with e|e
    · rwa [e]
    · rwa [e,neg_div,neg_neg,abs_sub_comm]
  rw [H_reflect hs,H_weight hs] at q
  unfold Reuleaux.w at w
  linarith [(abs_le.mp q).1]

theorem fixed_fit : ∃ C : ℝ, 0 < C ∧ ∀ K : Body,
    Fits (f₀ K) (f₁ K) (f₂ K) (d K+C*dist K triangle^2) := by
  obtain ⟨C,hC,rem⟩ := tangent_remainder
  refine ⟨2304*C,by positivity,fun K => ?_⟩
  obtain ⟨g,e⟩ := orbit_min triangle K
  obtain ⟨φ,hφ,f⟩ := copies g
  rw [f] at e
  change d K = _ at e
  let T := moved triangle (place φ (g 0))
  have b : dist T triangle ≤ 2*dist K triangle := by
    have u := dist_triangle T K triangle
    rw [dist_comm T K,← show d K = dist K T from e] at u
    linarith [d_le_dist K]
  have a : |φ| ≤ 48*dist K triangle := (angle_control (g 0) hφ).trans (by linarith)
  have q := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at q
  apply tangent_fit (φ:=φ) (p:=g 0)
  intro x
  have l : |angular K x-angular T x| ≤ d K :=
    (hausdorff_angular K T (d_nonneg K)).mp e.ge x
  have u : |angular T x-H x-tangent φ (g 0) x| ≤ C*φ^2 := rem _ _ _
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  obtain ⟨u₁,u₂⟩ := abs_le.mp u
  have c := mul_le_mul_of_nonneg_left q hC.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fixed_linearization : ∃ C : ℝ, 0 < C ∧ ∀ K : Body, UnitWidth K → Nodes K →
    |d K-linearDist K| ≤ C*dist K triangle^2 := by
  obtain ⟨B,hB,fit⟩ := fixed_fit
  obtain ⟨C,hC,rem⟩ := tangent_remainder
  refine ⟨B+16*C,by positivity,fun K h n => abs_le.mpr ⟨?_,?_⟩⟩
  · have e : linearDist K ≤ d K + B*dist K triangle^2 := (fit K).bound
    linarith [mul_nonneg hC.le (sq_nonneg (dist K triangle))]
  · rw [sub_le_comm]
    apply (fit K).lower
    intro r u
    rcases le_total (d K) r with le|le
    · exact (sub_le_self _ (by positivity)).trans le
    obtain ⟨φ,p,a,b⟩ := fit_tangent h n u
    have q := pow_le_pow_left₀ (abs_nonneg _) (a.trans
      (mul_le_mul_of_nonneg_left (le.trans (d_le_dist K)) (by norm_num))) 2
    rw [sq_abs] at q
    have test : dist K (moved triangle (place φ p)) ≤ r+C*φ^2 := by
      have hr := u.nonneg
      rw [hausdorff_angular _ _ (by positivity)]
      intro x
      obtain ⟨l,s⟩ := abs_le.mp (b x)
      obtain ⟨l',s'⟩ := abs_le.mp (rem φ p x)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have d' : d K ≤ r+C*φ^2 := (orbit_le triangle K _).trans test
    linarith [mul_le_mul_of_nonneg_left q hC.le,mul_nonneg hB.le (sq_nonneg (dist K triangle))]

end Reuleaux
