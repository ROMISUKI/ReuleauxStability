import Formalization.ReuleauxStability.Quadrants
import Formalization.ReuleauxStability.Rigidity

/-! Proposition 7.1, global upper bound. The antipodal supporting
point at an arc midpoint provides a harmonic majorant on the arc. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

lemma H_harmonic {x : ℝ} (hx : x ∈ sector) : H x = 1+harmonic vertex x := by
  rw [(H_sector hx).1,harmonic,vertex,real_inner_smul_right,normal_dot,
    ← cos_neg (L/2-x),neg_sub]
  ring

lemma triangle_radius {x : ℝ} (hx : x ∈ innerSector) : radius triangle x = 1 := by
  have e : H =ᶠ[𝓝 x] fun y => 1+harmonic vertex y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact H_harmonic (Ioo_subset_Icc_self hy)
  change deriv (deriv H) x + H x = _
  rw [e.deriv.deriv_eq,e.eq_of_nhds,deriv_const_add',(harmonic_second vertex x).deriv]
  ring

lemma triangle_radius_shift (x : ℝ) : radius triangle (x+L) = 1-radius triangle x := by
  have e : deriv (deriv H) (x+L) = -deriv (deriv H) x := by
    rw [← deriv_comp_add_const,show (fun y => deriv H (y+L)) =
      (fun y => -deriv H y) from funext H_deriv_shift,deriv.fun_neg]
  change deriv (deriv H) (x+L) + H (x+L) = 1 - (deriv (deriv H) x + H x)
  rw [e,H_shift]
  ring

lemma triangle_radius_period : Function.Periodic (radius triangle) (2*L) := by
  intro x
  rw [show x+2*L=x+L+L by ring,triangle_radius_shift,triangle_radius_shift]
  ring

lemma harmonic_integral (z : ℂ) : (∫ x in (0:ℝ)..L, harmonic z x) = harmonic z (L/2) := by
  have i : Continuous (fun t => z.re*cos t) := by fun_prop
  have j : Continuous (fun t => z.im*sin t) := by fun_prop
  simp only [harmonic,normal_inner]
  rw [intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_sin,
    integral_cos,sin_zero,cos_zero,cos_half,sin_half,cos_L,show sin L = S from rfl]
  ring

lemma integral_arc_le {K : Body} (h : UnitWidth K) :
    (∫ t in (0:ℝ)..L, angular K t) ≤ L + (angular K (L/2)-1) := by
  let p := contact K (-normal (L/2))
  have u : angular K (L/2) = 1+harmonic p (L/2) := by
    have e := h _ (normal_norm (L/2))
    rw [supp_contact K (-normal (L/2)),inner_neg_left] at e
    unfold angular harmonic p
    linarith
  have le : ∀ x ∈ sector, angular K x ≤ 1+harmonic p x := by
    intro x _
    rw [angular,add_comm]
    apply supp_le
    intro y hy
    exact disk_support (normal_norm _) (h.diameter hy (show p ∈ K from contact_mem _ _))
  have i := (harmonic_smooth p).continuous.intervalIntegrable (μ:=volume) 0 L
  have j := intervalIntegral.integral_mono_on L_pos.le
    ((continuous_angular K).intervalIntegrable 0 L) (intervalIntegrable_const.add i) le
  rw [intervalIntegral.integral_add intervalIntegrable_const i,
    intervalIntegral.integral_const,smul_eq_mul,harmonic_integral] at j
  linarith

lemma integral_arc_eq : (∫ t in (0:ℝ)..L, H t) = L + (H (L/2)-1) := by
  have e : EqOn H (fun t => 1+harmonic vertex t) (uIcc 0 L) := by
    rw [uIcc_of_le L_pos.le]
    exact fun _ hx => H_harmonic hx
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_add intervalIntegrable_const
    ((harmonic_smooth vertex).continuous.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,harmonic_integral,H_harmonic half_mem]
  ring

def arcProduct (K : Body) (x : ℝ) := angular K x * radius triangle x

lemma arcProduct_int (K : Body) (s t : ℝ) : IntervalIntegrable (arcProduct K) volume s t :=
  (radius_integrable triangle_width _ _).continuousOn_mul (continuous_angular K).continuousOn

lemma two_sectors (K : Body) (s : ℝ) (per : Function.Periodic (radius triangle) s) :
    (∫ x in s..2*L+s, arcProduct K x) = ∫ x in (0:ℝ)..L, angular (rotateBody K s) x := by
  have a : (∫ x in (0:ℝ)..L, arcProduct K (x+s)) =
      ∫ x in (0:ℝ)..L, angular (rotateBody K s) x := by
    apply intervalIntegral.integral_congr_Ioo_of_le L_pos.le
    intro x hx
    change arcProduct K (x+s) = angular (rotateBody K s) x
    rw [arcProduct,per x,triangle_radius hx,mul_one,angular_rotate]
  have b : (∫ x in (0:ℝ)..L, arcProduct K (x+(L+s))) = 0 := by
    have e : EqOn (fun x => arcProduct K (x+(L+s))) (fun _ => (0:ℝ)) innerSector := by
      intro x hx
      change arcProduct K (x+(L+s)) = 0
      rw [arcProduct,← add_assoc,per _,triangle_radius_shift,triangle_radius hx,sub_self,mul_zero]
    rw [intervalIntegral.integral_congr_Ioo_of_le L_pos.le e]
    simp
  rw [intervalIntegral.integral_comp_add_right,zero_add] at a
  rw [intervalIntegral.integral_comp_add_right,zero_add,← add_assoc,← two_mul] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (arcProduct_int _ s (L+s))
    (arcProduct_int _ _ _),a,b,add_zero]

lemma arcProduct_bound {K : Body} (h : UnitWidth K) (s : ℝ)
    (per : Function.Periodic (radius triangle) s) (ph : Function.Periodic H s) :
    (∫ x in s..2*L+s, arcProduct K x) - (∫ x in s..2*L+s, arcProduct triangle x) ≤
    dist K triangle := by
  have e : angular (rotateBody triangle s) = H := funext fun x =>
    (angular_rotate _ _ _).trans (ph x)
  rw [two_sectors K s per,two_sectors triangle s per,e,integral_arc_eq]
  have u := integral_arc_le (h.rotate s)
  rw [angular_rotate] at u
  have le : angular K (L/2+s) - H (L/2+s) ≤ dist K triangle :=
    supp_sub_le K triangle (normal_norm _)
  rw [ph _] at le
  linarith

lemma three_arcs (K : Body) :
    mixed K triangle =
      (∫ x in (0:ℝ)..2*L+0, arcProduct K x) +
      (∫ x in 2*L..2*L+2*L, arcProduct K x) +
      (∫ x in 2*L+2*L..2*L+(2*L+2*L), arcProduct K x) := by
  rw [add_zero,intervalIntegral.integral_add_adjacent_intervals (arcProduct_int _ _ _)
    (arcProduct_int _ _ _),intervalIntegral.integral_add_adjacent_intervals
    (arcProduct_int _ _ _) (arcProduct_int _ _ _),
    show 2*L+(2*L+2*L)=2*π by unfold L; ring]
  rfl

theorem global_upper {K : Body} (h : UnitWidth K) : excess K ≤ 3*d K := by
  obtain ⟨g,hg⟩ := move_to_best K triangle
  have u := h.move g
  have le := area_tangent_bound u triangle_width
  rw [moved_excess,show excess triangle = 0 by rw [excess,triangle_area,sub_self],
    sub_zero,three_arcs,three_arcs] at le
  have r := triangle_radius_period
  have a := arcProduct_bound u 0 (fun x => by rw [add_zero]) (fun x => by rw [add_zero])
  have b := arcProduct_bound u (2*L) r H_period
  have c := arcProduct_bound u _ (r.add_period r) (H_period.add_period H_period)
  change dist _ _ = d K at hg
  linarith

end Reuleaux
