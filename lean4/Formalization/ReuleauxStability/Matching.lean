import Formalization.ReuleauxStability.Triangle
import Formalization.ReuleauxStability.Motion
import Formalization.ReuleauxStability.Uniform

/-! Lemma 2.1, placement part. Existence of an exact matching for every
width-one body, and a quantitative matching starting from a closest copy. -/
noncomputable section
namespace Reuleaux
open Real Set Metric
open scoped RealInnerProductSpace

def switchSum (K : Body) (x : ℝ) :=
  angular K x - angular K (x+L) + angular K (x+2*L) - 1/2
def Nodes (K : Body) :=
  angular K 0 = 1/2 ∧ angular K L = 1/2 ∧ angular K (2*L) = 1/2

variable {K : Body} {x φ : ℝ}

@[fun_prop] lemma continuous_switchSum (K : Body) : Continuous (switchSum K) := by
  unfold switchSum; fun_prop

lemma switch_anti (h : UnitWidth K) (x : ℝ) : switchSum K (x+L) = -switchSum K x := by
  unfold switchSum
  rw [show x+L+L=x+2*L by ring,show x+L+2*L=x+π by unfold L; ring,h.angular_pi]
  ring

lemma switch_zero (h : UnitWidth K) : ∃ φ ∈ sector, switchSum K φ = 0 := by
  have e := switch_anti h 0
  rw [zero_add] at e
  rcases le_total (switchSum K 0) 0 with l|l
  · exact intermediate_value_Icc L_pos.le (continuous_switchSum K).continuousOn
      (show 0 ∈ Icc _ _ from ⟨l,by linarith⟩)
  · exact intermediate_value_Icc' L_pos.le (continuous_switchSum K).continuousOn
      (show 0 ∈ Icc _ _ from ⟨by linarith,l⟩)

def translator (u v : ℝ) : ℂ := ⟨u,(v-u/2)/S⟩
lemma translator_zero (u v : ℝ) : ⟪normal 0,translator u v⟫ = u := by
  rw [normal_inner]; simp [translator]
lemma translator_L (u v : ℝ) : ⟪normal L,translator u v⟫ = v := by
  rw [normal_inner,cos_L,show sin L=S from rfl]
  simp only [translator,div_mul_cancel₀ _ S_pos.ne']
  ring
lemma translator_twoL (u v : ℝ) : ⟪normal (2*L),translator u v⟫ = v-u := by
  rw [twoL,← normal_zero,inner_sub_left,translator_zero,translator_L]
lemma translator_bound (u v : ℝ) : ‖translator u v‖ ≤ 2*|u| + 2*|v| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [translator,abs_div,abs_of_pos S_pos]
  have a : |v-u/2| ≤ |v|+|u|/2 := by
    simpa [abs_div] using abs_sub v (u/2)
  have b : |v-u/2|/S ≤ 2*(|v|+|u|/2) := by
    rw [div_le_iff₀ S_pos]
    have c : 0 ≤ |v|+|u|/2 := by positivity
    nlinarith only [a,c,mul_le_mul_of_nonneg_left S_lower.le c]
  linarith

def correction (K : Body) (φ : ℝ) :=
  translator (1/2-angular K φ) (1/2-angular K (L+φ))

lemma nodes_of_switch (e : switchSum K φ = 0) :
    Nodes (moved K (place φ (correction K φ))) := by
  unfold Nodes correction
  rw [place_support,place_support,place_support,translator_zero,translator_L,translator_twoL,
    zero_add,add_comm L φ,add_comm (2*L) φ]
  unfold switchSum at e
  exact ⟨by ring,by ring,by linarith⟩

theorem matching (h : UnitWidth K) : ∃ g : Motion, Nodes (moved K g) := by
  obtain ⟨φ,_,e⟩ := switch_zero h
  exact ⟨_,nodes_of_switch e⟩

lemma switch_triangle (hx : x ∈ sector) : switchSum triangle x = -3*w x/2 := by
  change H x-H (x+L)+H (x+2*L)-1/2 = _
  have e : cos (x-L/2)/√3 = A x/2 := by
    rw [← A_cos,S_eq]
    have : 0 < √3 := by positivity
    field_simp
  rw [H_shift,H_period x,(H_sector hx).1,e,w]
  ring

lemma switch_error (K : Body) (x : ℝ) :
    |switchSum K x - switchSum triangle x| ≤ 3*dist K triangle := by
  have h := (hausdorff_angular K triangle dist_nonneg).mp le_rfl
  obtain ⟨a,b⟩ := abs_le.mp (h x)
  obtain ⟨c,d⟩ := abs_le.mp (h (x+L))
  obtain ⟨e,f⟩ := abs_le.mp (h (x+2*L))
  unfold switchSum
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma small_switch (small : dist K triangle ≤ L/48) :
    ∃ φ, |φ| ≤ 24*dist K triangle ∧ switchSum K φ = 0 := by
  let r := 24*dist K triangle
  have rp : 0 ≤ r := by unfold r; positivity
  have rl : r ≤ L/2 := by unfold r; linarith
  have hr : r ∈ sector := ⟨rp,by linarith⟩
  have wt := (weight_comparable hr).1
  rw [min_eq_left (by linarith)] at wt
  have le : switchSum K r ≤ 0 := by
    have e := (abs_le.mp (switch_error K r)).2
    rw [switch_triangle hr] at e
    unfold r at *
    linarith
  have ge : 0 ≤ switchSum K (-r) := by
    have e := (abs_le.mp (switch_error K (-r))).1
    have p := switch_anti triangle_width (-r)
    rw [neg_add_eq_sub,switch_triangle (flip_mem hr),w_flip] at p
    unfold r at *
    linarith
  obtain ⟨φ,hφ,e⟩ := intermediate_value_Icc' (show -r ≤ r by linarith)
    (continuous_switchSum K).continuousOn (show 0 ∈ Icc _ _ from ⟨le,ge⟩)
  exact ⟨φ,abs_le.mpr hφ,e⟩

lemma triangle_bounded (x : ℂ) (hx : x ∈ triangle) : ‖x‖ ≤ 2 := by
  have a := triangle_width.diameter hx (show vertex ∈ triangle from vertex_mem)
  rw [dist_eq_norm] at a
  have b : ‖vertex‖ ≤ 1 := by
    rw [vertex,norm_smul,normal_norm,mul_one,Real.norm_eq_abs,abs_neg,abs_of_nonneg
      (by positivity : 0 ≤ (√3)⁻¹)]
    apply inv_le_one_of_one_le₀
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
  have t := norm_add_le (x-vertex) vertex
  rw [sub_add_cancel] at t
  linarith

lemma H_lipschitz (x φ : ℝ) : |H (x+φ)-H x| ≤ 2*|φ| := by
  have e := normal_chord (x+φ) x
  rw [add_sub_cancel_left,Real.norm_eq_abs,← dist_eq_norm] at e
  have a := supp_lipschitz triangle triangle_bounded (normal (x+φ)) (normal x)
  have b := supp_lipschitz triangle triangle_bounded (normal x) (normal (x+φ))
  rw [dist_comm] at b
  unfold H angular
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma small_correction (K : Body) (φ : ℝ) :
    ‖correction K φ‖ ≤ 4*(dist K triangle + 2*|φ|) := by
  have b : ∀ x, H x = 1/2 → |1/2-angular K (x+φ)| ≤ dist K triangle + 2*|φ| := by
    intro x hx
    have h := (hausdorff_angular K triangle dist_nonneg).mp le_rfl (x+φ)
    change |angular K (x+φ) - H (x+φ)| ≤ _ at h
    rw [abs_sub_comm,← hx]
    exact (abs_sub_le _ _ _).trans (add_le_add h (H_lipschitz x φ))
  have e := b 0 H_zero
  rw [zero_add] at e
  have f := b L (by have e := H_shift 0; rw [zero_add,H_zero] at e; linarith)
  unfold correction
  apply (translator_bound _ _).trans
  linarith

lemma placement_bound (K : Body) (φ : ℝ) (p : ℂ) :
    dist (moved K (place φ p)) triangle ≤ dist K triangle + 2*|φ| + ‖p‖ := by
  rw [hausdorff_angular _ _ (by positivity)]
  intro x
  rw [place_support]
  have r := abs_real_inner_le_norm (normal x) p
  rw [normal_norm,one_mul] at r
  have a := (hausdorff_angular K triangle dist_nonneg).mp le_rfl (x+φ)
  have b := H_lipschitz x φ
  unfold H at b
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp r).1],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp r).2]⟩

theorem small_matching (K : Body) (small : d K ≤ L/48) :
    ∃ g : Motion, ∃ φ : ℝ, ∃ p : ℂ, |φ| ≤ 24*d K ∧ ‖p‖ ≤ 196*d K ∧
      Nodes (moved K g) ∧ dist (moved K g) triangle ≤ 245*d K ∧
      dist (moved K g) (moved triangle (place φ p)) = d K := by
  obtain ⟨r,hr⟩ := move_to_best K triangle
  change dist (moved K r) triangle = d K at hr
  obtain ⟨φ,hφ,e⟩ := small_switch (hr.trans_le small)
  let p := correction (moved K r) φ
  have hp := small_correction (moved K r) φ
  change ‖p‖ ≤ _ at hp
  have hb := placement_bound (moved K r) φ p
  refine ⟨r.trans (place φ p),φ,p,by linarith,by linarith,?_⟩
  rw [← moved_twice,moved_dist,hr]
  exact ⟨nodes_of_switch e,by linarith,rfl⟩

end Reuleaux
