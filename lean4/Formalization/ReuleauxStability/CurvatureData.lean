import Formalization.ReuleauxStability.SixLayers

/-! Identification of the three sector measures with the absolute
curvature discrepancies in §2, and of their six rescaled densities
with the zero-extended functions of §4. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter

def curvatureGap (K : Body) (z x : ℝ) := |radius K (z+x)-radius triangle (z+x)|
def sectorDensity (q : ℝ → ℝ) := (box L).withDensity (fun x => ENNReal.ofReal (q x))
def rescaledHalf (q : ℝ → ℝ) (s x : ℝ) :=
  (Ioo 0 (L/2)).indicator q (s*x)

variable {K : Body} {q : ℝ → ℝ} {μ : Measure ℝ} {s : ℝ}

lemma radius_rotate (K : Body) (t x : ℝ) :
    radius (rotateBody K t) x = radius K (x+t) := by
  rw [radius,radius,angular_rotate,show deriv (angular (rotateBody K t)) =
    (fun y => deriv (angular K) (y+t)) from funext (deriv_rotate K t),deriv_comp_add_const]

lemma measurable_curvatureGap (K : Body) (z : ℝ) : Measurable (curvatureGap K z) := by
  have a (T : Body) : Measurable (radius T) :=
    (measurable_deriv _).add (continuous_angular T).measurable
  exact (((a K).sub (a triangle)).abs).comp (measurable_const.add measurable_id)

theorem curvature_measures (h : UnitWidth K) :
    μ₀ K = sectorDensity (curvatureGap K 0) ∧
    μ₁ K = sectorDensity (curvatureGap K L) ∧
    μ₂ K = sectorDensity (curvatureGap K (2*L)) := by
  have t : box L ≤ volume := Measure.restrict_le_self
  have a := ae_inner (le_refl (box L))
  refine ⟨withDensity_congr_ae ?_,withDensity_congr_ae ?_,withDensity_congr_ae ?_⟩
  · filter_upwards [a,ae_mono t h.defect_bounds] with x hx b
    rw [curvatureGap,zero_add,triangle_radius hx,abs_sub_comm,← defect,abs_of_nonneg b.1]
  · have w : UnitWidth (arc₁ K) := h.rotate _
    filter_upwards [a,ae_mono t w.defect_bounds] with x hx b
    have l : defect (arc₁ K) x = radius K (x+L) := by
      rw [defect,arc₁,radius_rotate,← add_assoc,h.radius_pi,sub_sub_cancel]
    rw [l] at b
    rw [l,curvatureGap,add_comm L x,triangle_radius_shift,triangle_radius hx,
      sub_self,sub_zero,abs_of_nonneg b.1]
  · have w : UnitWidth (arc₂ K) := h.rotate _
    filter_upwards [a,ae_mono t w.defect_bounds] with x hx b
    have l : defect (arc₂ K) x = 1-radius K (x+2*L) := by rw [defect,arc₂,radius_rotate]
    rw [l] at b
    rw [l,curvatureGap,add_comm (2*L) x,triangle_radius_period x,triangle_radius hx,
      abs_sub_comm,abs_of_nonneg b.1]

lemma left_density (q : ℝ → ℝ) :
    left (sectorDensity q) = (box (L/2)).withDensity (fun x => ENNReal.ofReal (q x)) := by
  have a : Iic (L/2) ∩ Ioc 0 L = Ioc 0 (L/2) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun b => ⟨b.2.1,b.1⟩,fun b => ⟨b.2,b.1,b.2.trans half_mem.2⟩⟩
  rw [left,sectorDensity,restrict_withDensity measurableSet_Iic,box,
    Measure.restrict_restrict measurableSet_Iic,a]

lemma right_density (m : Measurable q) :
    right (sectorDensity q) = (box (L/2)).withDensity (fun x => ENNReal.ofReal (q (L-x))) := by
  let f := fun x => L-x
  have mf : Measurable f := by unfold f; fun_prop
  have a : (Iic (L/2))ᶜ ∩ Ioc 0 L = f ⁻¹' Ico 0 (L/2) := by
    ext x
    simp only [mem_inter_iff,mem_compl_iff,mem_Iic,mem_Ioc,mem_preimage,mem_Ico,f,not_le]
    constructor
    · rintro ⟨h,_,l⟩
      exact ⟨by linarith,by linarith⟩
    rintro ⟨h,l⟩
    exact ⟨by linarith,by linarith [L_pos],by linarith⟩
  have b : (volume.restrict (f ⁻¹' Ico 0 (L/2))).map f = box (L/2) := by
    rw [← Measure.restrict_map mf measurableSet_Ico,
      show (volume : Measure ℝ).map f = volume from (volume.measurePreserving_sub_left L).map_eq,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rw [right,sectorDensity,restrict_withDensity measurableSet_Iic.compl,box,
    Measure.restrict_restrict measurableSet_Iic.compl,a,← b]
  ext1 t ht
  rw [rev,Measure.map_apply mf ht,withDensity_apply _ (mf ht),withDensity_apply _ ht,
    setLIntegral_map (f:=fun x => ENNReal.ofReal (q (L-x))) ht (m.comp mf).ennreal_ofReal mf]
  simp only [f,sub_sub_cancel]

lemma outward_density (m : Measurable q) (b : ∀ x, 0 ≤ q x) (p : 0 < s)
    (e : μ = (box (L/2)).withDensity (fun x => ENNReal.ofReal (q x))) :
    outward μ s =ᵐ[rayVolume] rescaledHalf q s := by
  let g := (Ioo 0 (L/2)).indicator (fun x => ENNReal.ofReal (q x))
  have i : μ = rayVolume.withDensity g := by
    unfold g
    rw [e,withDensity_indicator measurableSet_Ioo,rayVolume,
      Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h : μ.rnDeriv rayVolume =ᵐ[rayVolume] g := by
    rw [i]
    exact Measure.rnDeriv_withDensity _ (m.ennreal_ofReal.indicator measurableSet_Ioo)
  have a := (ae_restrict_iff' measurableSet_Ioi).mp h
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) p.ne').ae a] with x hx
  intro u
  have d : μ.rnDeriv rayVolume (s*x) = g (s*x) := hx (mul_pos p u)
  by_cases l : s*x ∈ Ioo 0 (L/2)
  · simp only [outward,d,g,rescaledHalf,indicator_of_mem l,ENNReal.toReal_ofReal (b _)]
  simp only [outward,d,g,rescaledHalf,indicator_of_notMem l,ENNReal.toReal_zero]

def OutwardPair (μ : Measure ℝ) (K : Body) (z s : ℝ) :=
  (outward (left μ) s =ᵐ[rayVolume] rescaledHalf (curvatureGap K z) s) ∧
  (outward (right μ) s =ᵐ[rayVolume] rescaledHalf (fun x => curvatureGap K z (L-x)) s)

theorem six_curvature_densities (h : UnitWidth K) (p : 0 < s) :
    OutwardPair (μ₀ K) K 0 s ∧ OutwardPair (μ₁ K) K L s ∧ OutwardPair (μ₂ K) K (2*L) s := by
  have a (z : ℝ) : OutwardPair (sectorDensity (curvatureGap K z)) K z s := by
    have m := measurable_curvatureGap K z
    exact ⟨outward_density m (fun _ => abs_nonneg _) p (left_density _),
      outward_density (m.comp (measurable_const.sub measurable_id)) (fun _ => abs_nonneg _) p
        (right_density m)⟩
  obtain ⟨i,j,k⟩ := curvature_measures h
  rw [i,j,k]
  exact ⟨a _,a _,a _⟩

end Reuleaux
