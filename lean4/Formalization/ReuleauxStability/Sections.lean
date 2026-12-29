import Formalization.ReuleauxStability.Curvature
import Formalization.ReuleauxStability.Motion

/-! Vertical sections of a unit width body. Both semicircles of normals
parametrize graphs, even when the contact point stays still on a whole
interval of normals. The area here is planar Lebesgue measure. -/
noncomputable section
namespace Reuleaux
open MeasureTheory Real Set
open scoped RealInnerProductSpace

def X (K : Body) (t : ℝ) := (contact K (normal t)).re
def Y (K : Body) (t : ℝ) := (contact K (normal t)).im
def spanX (K : Body) := Icc (X K π) (X K 0)

variable {K : Body} {t x y : ℝ}

lemma X_end (K : Body) : X K (2*π) = X K 0 := by
  unfold X
  rw [two_mul,normal_pi,show normal π = -1 from Complex.exp_pi_mul_I,neg_neg,normal_zero]
lemma Y_end (K : Body) : Y K (2*π) = Y K 0 := by
  unfold Y
  rw [two_mul,normal_pi,show normal π = -1 from Complex.exp_pi_mul_I,neg_neg,normal_zero]

lemma UnitWidth.X_lip (h : UnitWidth K) : LipschitzWith 1 (X K) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,X,X,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    ((h.contact_lipschitz (normal_norm s) (normal_norm t)).trans (normal_chord _ _))

lemma UnitWidth.Y_lip (h : UnitWidth K) : LipschitzWith 1 (Y K) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,Y,Y,← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans
    ((h.contact_lipschitz (normal_norm s) (normal_norm t)).trans (normal_chord _ _))

lemma re_mem {z : ℂ} (hz : z ∈ K) : z.re ∈ spanX K := by
  have a := inner_le_supp hz (normal 0)
  have b := inner_le_supp hz (normal π)
  rw [supp_contact,normal_inner,normal_inner,cos_zero,sin_zero] at a
  rw [supp_contact,normal_inner,normal_inner,cos_pi,sin_pi] at b
  unfold spanX X
  exact ⟨by linarith,by linarith⟩

lemma X_range (K : Body) (t : ℝ) : X K t ∈ spanX K := re_mem (contact_mem K _)
lemma X_order (K : Body) : X K π ≤ X K 0 := (X_range K 0).1
lemma XY_mem (K : Body) (t : ℝ) : (⟨X K t,Y K t⟩ : ℂ) ∈ K := contact_mem K _

lemma UnitWidth.section_test (h : UnitWidth K) (hy : (⟨X K t,y⟩ : ℂ) ∈ K)
    (le : (Y K t-y)*sin t ≤ 0) : y = Y K t := by
  have q := h.quadratic (normal_norm t) hy
  rw [normal_inner,Complex.sub_re,Complex.sub_im] at q
  change _ ≤ 2*((X K t-X K t)*cos t + (Y K t-y)*sin t) at q
  rw [sub_self,zero_mul,zero_add] at q
  have eq : contact K (normal t) - (⟨X K t,y⟩ : ℂ) = 0 := by
    apply norm_eq_zero.mp
    nlinarith
  exact congrArg Complex.im (sub_eq_zero.mp eq).symm

lemma UnitWidth.upper (h : UnitWidth K) (ht : t ∈ Icc 0 π)
    (hy : (⟨X K t,y⟩ : ℂ) ∈ K) : y ≤ Y K t := by
  rcases le_total y (Y K t) with le|le
  · exact le
  exact (h.section_test hy (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))).le

lemma UnitWidth.lower (h : UnitWidth K) (ht : t ∈ Icc π (2*π))
    (hy : (⟨X K t,y⟩ : ℂ) ∈ K) : Y K t ≤ y := by
  rcases le_total (Y K t) y with le|le
  · exact le
  have s := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1)
    (show t-π ≤ π by linarith [ht.2])
  rw [sin_sub_pi] at s
  exact (h.section_test hy (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le)
    (by linarith))).ge

lemma graph_on (h : UnitWidth K) {a b : ℝ}
    (sur : ∀ x ∈ spanX K, ∃ t ∈ Icc a b, X K t = x)
    (uniq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, X K s = X K t → Y K s = Y K t) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc a b, g (X K t) = Y K t := by
  let f : Icc a b → Icc (X K π) (X K 0) := fun t => ⟨X K t, X_range _ _⟩
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨t,ht,e⟩ := sur x x.property
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  have cf : Continuous f :=
    (h.X_lip.continuous.comp continuous_subtype_val).subtype_mk _
  have q := Topology.IsQuotientMap.of_surjective_continuous sf cf
  choose u hu using sf
  let g := fun x => Y K (u x)
  have e : ∀ t, g (f t) = Y K t := by
    intro t
    exact uniq _ (u (f t)).property _ t.property (congrArg Subtype.val (hu (f t)))
  have cg : Continuous g := by
    rw [q.continuous_iff]
    rw [show g ∘ f = _ from funext e]
    exact h.Y_lip.continuous.comp continuous_subtype_val
  refine ⟨IccExtend (X_order K) g,cg.Icc_extend',fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ (X_range K t)]
  exact e ⟨t,ht⟩

lemma top_sur (h : UnitWidth K) (x : ℝ) (hx : x ∈ spanX K) :
    ∃ t ∈ Icc 0 π, X K t = x :=
  intermediate_value_Icc' pi_pos.le h.X_lip.continuous.continuousOn hx
lemma bottom_sur (h : UnitWidth K) (x : ℝ) (hx : x ∈ spanX K) :
    ∃ t ∈ Icc π (2*π), X K t = x :=
  intermediate_value_Icc (show π ≤ 2*π by linarith [pi_pos])
    h.X_lip.continuous.continuousOn (by rw [X_end]; exact hx)

lemma section_between (hu : (⟨x,y⟩ : ℂ) ∈ K) {z r : ℝ} (hv : (⟨x,z⟩ : ℂ) ∈ K)
    (hr : r ∈ Icc y z) : (⟨x,r⟩ : ℂ) ∈ K := by
  apply (mem_iff_support K).mpr
  intro u _
  have a := inner_le_supp hu u
  have b := inner_le_supp hv u
  simp only [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im] at *
  rcases le_total 0 u.im with p|p
  · nlinarith only [b,mul_le_mul_of_nonneg_right hr.2 p]
  · nlinarith only [a,mul_le_mul_of_nonpos_right hr.1 p]

lemma section_graphs (h : UnitWidth K) :
    ∃ g f : ℝ → ℝ, Continuous g ∧ Continuous f ∧
      (∀ t ∈ Icc 0 π, g (X K t) = Y K t) ∧
      (∀ t ∈ Icc π (2*π), f (X K t) = Y K t) ∧
      ∀ x ∈ spanX K, f x ≤ g x ∧ ∀ y, (⟨x,y⟩ : ℂ) ∈ K ↔ y ∈ Icc (f x) (g x) := by
  obtain ⟨g,cg,eg⟩ := graph_on h (top_sur h) (by
    intro s hs t ht e
    exact le_antisymm (h.upper ht (by rw [← e]; exact XY_mem _ _))
      (h.upper hs (by rw [e]; exact XY_mem _ _)))
  obtain ⟨f,cf,ef⟩ := graph_on h (bottom_sur h) (by
    intro s hs t ht e
    exact le_antisymm (h.lower hs (by rw [e]; exact XY_mem _ _))
      (h.lower ht (by rw [← e]; exact XY_mem _ _)))
  refine ⟨g,f,cg,cf,eg,ef,fun x hx => ?_⟩
  obtain ⟨t,ht,et⟩ := top_sur h x hx
  obtain ⟨s,hs,es⟩ := bottom_sur h x hx
  have up : ∀ y, (⟨x,y⟩ : ℂ) ∈ K → y ≤ g x := by
    rw [← et,eg t ht]; exact fun _ => h.upper ht
  have lo : ∀ y, (⟨x,y⟩ : ℂ) ∈ K → f x ≤ y := by
    rw [← es,ef s hs]; exact fun _ => h.lower hs
  have u : (⟨x,g x⟩ : ℂ) ∈ K := by rw [← et,eg t ht]; exact XY_mem _ _
  have v : (⟨x,f x⟩ : ℂ) ∈ K := by rw [← es,ef s hs]; exact XY_mem _ _
  exact ⟨lo _ u,fun y => ⟨fun hy => ⟨lo _ hy,up _ hy⟩,section_between v u⟩⟩

lemma vertical_area (K : Body) {f g : ℝ → ℝ}
    (s : ∀ x ∈ spanX K, f x ≤ g x ∧ ∀ y, (⟨x,y⟩ : ℂ) ∈ K ↔ y ∈ Icc (f x) (g x)) :
    volume.real (K : Set ℂ) = ∫ x in X K π..X K 0, g x - f x := by
  let F := (K : Set ℂ).indicator (1 : ℂ → ℝ)
  have m := K.isCompact.measurableSet
  have i : Integrable F volume := (integrable_indicator_iff m).mpr
    (integrableOn_const K.isCompact.measure_lt_top.ne)
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  have emb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have v : volume.real (K : Set ℂ) = ∫ x : ℝ, ∫ y : ℝ, F ⟨x,y⟩ := by
    rw [← integral_indicator_one m,← mp.integral_comp emb]
    exact integral_prod _ ((mp.integrable_comp_emb emb).mpr i)
  have e : (fun x : ℝ => ∫ y : ℝ, F ⟨x,y⟩) = (spanX K).indicator (fun x => g x - f x) := by
    funext x
    by_cases hx : x ∈ spanX K
    · obtain ⟨le,h⟩ := s x hx
      rw [indicator_of_mem hx,← volume_real_Icc_of_le le,← integral_indicator_one measurableSet_Icc]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by simp [F,indicator,h y])
    · rw [indicator_of_notMem hx]
      have n : ∀ y : ℝ, (⟨x,y⟩ : ℂ) ∉ K := fun _ hy => hx (re_mem hy)
      simp [F,n]
  rw [v,e,spanX,integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le (X_order K),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

end Reuleaux
