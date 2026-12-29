import Formalization.ReuleauxStability.Tails

/-! The probability measure in §3 and Corollary 5.3. Angles are
represented in [0,π], with the two endpoints at distance zero. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

def angularGap (x y : ℝ) := short |x-y|
def atOffset (μ : Measure ℝ) (z : ℝ) :=
  (μ.withDensity (fun x => ENNReal.ofReal (wt x))).map (fun x => z+x)
def angularLaw (K : Body) : Measure ℝ :=
  ENNReal.ofReal (S*sectorMass K)⁻¹ •
    (atOffset (μ₀ K) 0 + atOffset (μ₁ K) L + atOffset (μ₂ K) (2*L))

def angleTest (μ : Measure ℝ) (z : ℝ) (f : ℝ → ℝ) := ∫ x, f (z+x)*wt x ∂μ
def chartTest (μ ν ξ : Measure ℝ) (z : ℝ) (f : ℝ → ℝ) :=
  (∫ x, f |z-x| * wt x ∂μ) + (∫ x, f (short (L-z+x))*wt x ∂ν) +
    (∫ x, f (short (z+(L-x)))*wt x ∂ξ)

variable {μ ν ξ : Measure ℝ} {K : Body} {z t x : ℝ} {f : ℝ → ℝ}

@[fun_prop] lemma continuous_angularGap (z : ℝ) : Continuous (angularGap z) := by
  unfold angularGap; fun_prop

lemma angularGap_bounds (a : z ∈ Icc 0 π) (b : x ∈ Icc 0 π) :
    angularGap z x ∈ Icc 0 π := by
  have y : |z-x| ≤ π := abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  exact ⟨le_min (abs_nonneg _) (sub_nonneg.mpr y),(min_le_left ..).trans y⟩

lemma offset_test (h : μ ≤ box L) (l : z ∈ Icc 0 (2*L)) (m : Measurable f)
    (b : ∀ x ∈ Icc 0 π, |f x| ≤ 4) :
    Integrable f (atOffset μ z) ∧ (∫ x, f x ∂atOffset μ z) = angleTest μ z f := by
  let σ := μ.withDensity (fun x => ENNReal.ofReal (wt x))
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal
    (integrable_sector h continuous_wt).hasFiniteIntegral
  have i : Measurable (fun x => z+x) := by fun_prop
  rw [atOffset,integrable_map_measure m.aestronglyMeasurable i.aemeasurable,
    integral_map i.aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul continuous_wt.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  constructor
  · apply Integrable.of_bound (μ:=σ) (m.comp i).aestronglyMeasurable 4
    have a : σ ≪ μ := withDensity_absolutelyContinuous _ _
    filter_upwards [a.ae_le (ae_sector h)] with x hx
    rw [Real.norm_eq_abs]
    exact b _ ⟨add_nonneg l.1 hx.1,by
      change z+x ≤ π
      linarith [l.2,hx.2,show π=3*L by unfold L; ring]⟩
  apply integral_congr_ae
  filter_upwards [ae_sector h] with x hx
  rw [ENNReal.toReal_ofReal (wt_nn hx),smul_eq_mul,mul_comm]

lemma law_test (h : UnitWidth K) (m : Measurable f) (b : ∀ x ∈ Icc 0 π, |f x| ≤ 4) :
    (∫ x, f x ∂angularLaw K) =
      (angleTest (μ₀ K) 0 f+angleTest (μ₁ K) L f+angleTest (μ₂ K) (2*L) f)/(S*sectorMass K) := by
  obtain ⟨a₁,b₁⟩ := offset_test (μ:=μ₀ K) h.defect_cap
    (show (0:ℝ) ∈ Icc 0 (2*L) from ⟨le_rfl,by linarith [L_pos]⟩) m b
  obtain ⟨a₂,b₂⟩ := offset_test (μ:=μ₁ K) (h.rotate _).defect_cap
    (show L ∈ Icc 0 (2*L) from ⟨L_pos.le,by linarith [L_pos]⟩) m b
  obtain ⟨a₃,b₃⟩ := offset_test (μ:=μ₂ K) (h.rotate _).defect_cap
    (show 2*L ∈ Icc 0 (2*L) from ⟨by linarith [L_pos],le_rfl⟩) m b
  rw [angularLaw,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr
    (mul_nonneg S_pos.le (sectorMass_nonneg h))),smul_eq_mul,
    integral_add_measure (a₁.add_measure a₂) a₃,integral_add_measure a₁ a₂,b₁,b₂,b₃,div_eq_inv_mul]

theorem angular_probability (h : UnitWidth K) (p : 0 < sectorMass K) :
    IsProbabilityMeasure (angularLaw K) := by
  have a := law_test h (measurable_const (a:=(1:ℝ))) (by intros; norm_num)
  simp only [integral_const,smul_eq_mul,mul_one,angleTest,one_mul,← E_integral] at a
  rw [← total,total_eq,← sectorMass,div_self (mul_pos S_pos p).ne'] at a
  exact isProbabilityMeasure_iff_real.mpr a

lemma angular_support (h : UnitWidth K) (p : 0 < sectorMass K) :
    ∀ᵐ x ∂angularLaw K, x ∈ Icc 0 π := by
  have := angular_probability h p
  have i : MeasurableSet (Icc (0:ℝ) π)ᶜ := measurableSet_Icc.compl
  let f := (Icc (0:ℝ) π)ᶜ.indicator (1 : ℝ → ℝ)
  have z (x : ℝ) (hx : x ∈ Icc 0 π) : f x = 0 := indicator_of_notMem (not_not.mpr hx) _
  have a (μ : Measure ℝ) (k : μ ≤ box L) (u : ℝ) (w : u ∈ Icc 0 (2*L)) :
      angleTest μ u f = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_sector k] with x hx
    rw [z _ ⟨add_nonneg w.1 hx.1,by linarith [w.2,hx.2,show π=3*L by unfold L; ring]⟩,zero_mul,
      Pi.zero_apply]
  have m := law_test h (f:=f) (measurable_const.indicator i) (fun x hx => by rw [z _ hx]; norm_num)
  rw [a (μ₀ K) h.defect_cap 0 ⟨le_rfl,by linarith [L_pos]⟩,a (μ₁ K) (h.rotate _).defect_cap L
    ⟨L_pos.le,by linarith [L_pos]⟩,a (μ₂ K) (h.rotate _).defect_cap (2*L)
    ⟨by linarith [L_pos],le_rfl⟩] at m
  unfold f at m
  rw [integral_indicator_one i,add_zero,add_zero,zero_div,measureReal_eq_zero_iff] at m
  exact mem_ae_iff.mpr m

lemma gap_near (hx : x ∈ sector) (hz : z ∈ sector) (u : ℝ) :
    angularGap (u+z) (u+x) = |z-x| := by
  rw [angularGap,add_sub_add_left_eq_sub,short,min_eq_left]
  linarith [sector_span hz hx,L_half_pi]

lemma gap_next (hx : x ∈ sector) (hz : z ∈ sector) (u : ℝ) :
    angularGap (u+z) (u+L+x) = short (L-z+x) := by
  rw [angularGap,abs_of_nonpos (by linarith [hx.1,hz.2]),
    show -(u+z-(u+L+x)) = L-z+x by ring]

lemma gap_last (hx : x ∈ sector) (hz : z ∈ sector) :
    angularGap z (2*L+x) = short (z+(L-x)) := by
  rw [angularGap,abs_of_nonpos (by linarith [hz.2,hx.1,L_pos]),short,short,min_comm]
  congr 1 <;> unfold L <;> ring

lemma gap_symm (x z : ℝ) : angularGap x z = angularGap z x := by
  rw [angularGap,angularGap,abs_sub_comm]

lemma angular_charts (h : UnitWidth K) (hz : z ∈ sector) (m : Measurable f)
    (b : ∀ x ∈ Icc 0 π, |f x| ≤ 4) :
    let test := fun t => ∫ x, f (angularGap t x) ∂angularLaw K
    test z = chartTest (μ₀ K) (μ₁ K) (μ₂ K) z f/(S*sectorMass K) ∧
    test (L+z) = chartTest (μ₁ K) (μ₂ K) (μ₀ K) z f/(S*sectorMass K) ∧
    test (2*L+z) = chartTest (μ₂ K) (μ₀ K) (μ₁ K) z f/(S*sectorMass K) := by
  have d : π=3*L := by unfold L; ring
  have a : μ₀ K ≤ box L := h.defect_cap
  have c : μ₁ K ≤ box L := (h.rotate _).defect_cap
  have e : μ₂ K ≤ box L := (h.rotate _).defect_cap
  have t (u : ℝ) (hu : u ∈ Icc 0 π) := law_test h (f:=fun x => f (angularGap u x))
    (m.comp (continuous_angularGap u).measurable) (fun _ hx => b _ (angularGap_bounds hu hx))
  have i : z ∈ Icc 0 π := ⟨hz.1,by linarith [hz.2,L_pos]⟩
  have j : L+z ∈ Icc 0 π := ⟨by linarith [hz.1,L_pos],by linarith [hz.2,L_pos]⟩
  have k : 2*L+z ∈ Icc 0 π := ⟨by linarith [hz.1,L_pos],by linarith [hz.2]⟩
  dsimp only
  rw [t _ i,t _ j,t _ k]
  unfold chartTest angleTest
  have l (x : ℝ) (hx : x ∈ sector) : angularGap z (L+x) = short (L-z+x) := by
    simpa using gap_next hx hz 0
  have r (x : ℝ) (hx : x ∈ sector) : angularGap (L+z) x = short (z+(L-x)) := by
    rw [gap_symm,add_comm z]
    simpa using gap_next hz hx 0
  have w (x : ℝ) (hx : x ∈ sector) : angularGap (2*L+z) (L+x) = short (z+(L-x)) := by
    rw [gap_symm,add_comm z, two_mul]; exact gap_next hz hx L
  have o (x : ℝ) (hx : x ∈ sector) : angularGap (2*L+z) x = short (L-z+x) := by
    rw [gap_symm,gap_last hz hx,add_comm x]
  have u (x : ℝ) (hx : x ∈ sector) : angularGap (L+z) (2*L+x) = short (L-z+x) := by
    rw [two_mul]; exact gap_next hx hz L
  have v (x : ℝ) (hx : x ∈ sector) : angularGap z x = |z-x| := by simpa using gap_near hx hz 0
  have rot (a b c : ℝ) : a+b+c=b+c+a := by ring
  simp only [zero_add]
  constructor
  · congr 2
    · congr 1
      · exact integral_congr_ae ((ae_sector a).mono fun x hx => by simp only [v x hx])
      · exact integral_congr_ae ((ae_sector c).mono fun x hx => by simp only [l x hx])
    · exact integral_congr_ae ((ae_sector e).mono fun _ hx => by simp only [gap_last hx hz])
  constructor
  · rw [rot]
    congr 2
    · congr 1
      · exact integral_congr_ae ((ae_sector c).mono fun _ hx => by simp only [gap_near hx hz])
      · exact integral_congr_ae ((ae_sector e).mono fun x hx => by simp only [u x hx])
    · exact integral_congr_ae ((ae_sector a).mono fun x hx => by simp only [r x hx])
  rw [rot,rot]
  congr 2
  · congr 1
    · exact integral_congr_ae ((ae_sector e).mono fun _ hx => by simp only [gap_near hx hz])
    · exact integral_congr_ae ((ae_sector a).mono fun x hx => by simp only [o x hx])
  · exact integral_congr_ae ((ae_sector c).mono fun x hx => by simp only [w x hx])

end Reuleaux
