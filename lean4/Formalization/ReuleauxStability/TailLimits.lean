import Formalization.ReuleauxStability.TailWeight

/-! Changing the radius and the normalization in Corollary 5.3.
The common-depth test gives sufficiency directly, including its sharp
coefficient, without assuming convergence of the six densities. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {ι : Type*} {F : Filter ι} {K : ι → Body}

def Thin (F : Filter ι) (K : ι → Body) :=
  ∀ R : ℝ, 1 < R → Tendsto (fun i =>
    tailWeight (K i) (R*layerScale (K i))/layerScale (K i)^3) F (𝓝 0)

def TailCondition (F : Filter ι) (K : ι → Body) :=
  ∀ R : ℝ, 1 < R → Tendsto (fun i =>
    tailFraction (K i) (R*distanceScale (K i))/√(d (K i))) F (𝓝 0)

lemma Small.first (s : Small F K) :
    Tendsto (fun i => excess (K i)/(S*sectorMass (K i))) F (𝓝 leading) ∧
    Tendsto (fun i => (d (K i)-linearDist (K i))/(S*sectorMass (K i))) F (𝓝 0) :=
  matched_limits ((s.good.and s.pos).mono fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩) s.small

lemma Small.of_linear_gain (s : Small F K) (g : Tendsto (fun i => linearGain (K i)) F (𝓝 gamma)) :
    Tendsto (fun i => gain (K i)) F (𝓝 beta) := by
  have y : Tendsto (fun i => (leading*d (K i)-excess (K i))/layerScale (K i)^3) F (𝓝 gamma) := by
    have e := g.add s.error
    rw [add_zero] at e
    exact e.congr' (Eventually.of_forall fun i => by rw [linearGain,← add_div]; ring)
  have l := tendsto_nhds_of_tendsto_nhdsWithin s.scale
  have e : Tendsto (fun i => d (K i)/layerScale (K i)^2) F (𝓝 (1/2)) := by
    have r := ((y.mul l).add (s.first.1.div_const 2)).div_const leading
    rw [mul_zero,zero_add,div_right_comm,div_self leading_pos.ne'] at r
    apply r.congr'
    filter_upwards [s.good,scale_range s.scale] with i h p
    rw [layer_total h.1]
    have v := p.1
    have a := leading_pos
    field_simp
    ring
  have b : gamma / (√(1/2))^3 = beta := by
    rw [sqrt_div (by norm_num),sqrt_one,beta]
    have : 0 < √2 := by positivity
    field_simp
  rw [← b]
  apply (y.div (e.sqrt.pow 3) (by positivity)).congr'
  filter_upwards [scale_range s.scale] with i p
  simp only [Pi.div_apply,sqrt_div (d_nonneg _),sqrt_sq p.1.le,div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 3 p.1.ne'),gain]

lemma Small.upper_scale (s : Small F K) {R : ℝ} (p : 1 < R) :
    ∀ᶠ i in F, distanceScale (K i) ≤ R*layerScale (K i) := by
  have b : 0 < R^2-1 := by nlinarith
  filter_upwards [s.first.2.eventually (Iio_mem_nhds b),s.pos,s.good] with i a m h
  have l := (div_lt_iff₀ (mul_pos S_pos m)).mp (show _ < R^2-1 from a)
  have q := actual_linear_bound h.1 h.2.1
  change linearDist (K i) ≤ S*sectorMass (K i) at q
  have r : 0 < R := by linarith
  rw [distanceScale,sqrt_le_iff,mul_pow,layer_sq h.1]
  exact ⟨mul_nonneg r.le (sqrt_nonneg _),by linarith only [l,q]⟩

lemma Small.thin (s : Small F K) (h : TailCondition F K) : Thin F K := by
  intro R r
  obtain ⟨a,b,c⟩ := exists_between r
  have p : 0 < a := zero_lt_one.trans b
  have e := h a b
  apply tendsto_const_nhds.squeeze' e
  · filter_upwards [s.good,scale_range s.scale] with i v q
    exact div_nonneg (tail_nn v.1 _) (pow_nonneg q.1.le 3)
  filter_upwards [s.good,s.pos,scale_range s.scale,
    s.upper_scale ((one_lt_div p).mpr c),s.upper_scale (by norm_num : (1:ℝ)<4/3)] with i w m u l v
  have t := w.2.2
  have z : √(d (K i)) ≤ layerScale (K i) := by
    rw [distanceScale] at v
    have g := pow_le_pow_left₀ (sqrt_nonneg _) v 2
    rw [sq_sqrt (by positivity)] at g
    exact (sqrt_le_iff.mpr ⟨u.1.le,by nlinarith only [g,sq_nonneg (layerScale (K i))]⟩)
  have k : a*distanceScale (K i) ≤ R*layerScale (K i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p] at l
    linarith only [l]
  rw [tailFraction,div_div]
  apply div_le_div₀ (tail_nn w.1 _) (tail_anti w.1 k) (mul_pos m (sqrt_pos.mpr t))
  rw [layer_mass w.1,pow_succ _ 2]
  exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) kappa_le) z (sqrt_nonneg _) (sq_nonneg _)

lemma Small.tails (s : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta))
    (h : Thin F K) : TailCondition F K := by
  intro R r
  obtain ⟨a,b,c⟩ := exists_between r
  have p : 0 < R := by linarith
  have q := s.ratio g
  have f := (tendsto_const_nhds (x:=(8:ℝ))).mul (h a b)
  rw [mul_zero] at f
  apply tendsto_const_nhds.squeeze' f
  · filter_upwards [s.good,s.pos] with i w m
    exact div_nonneg (div_nonneg (tail_nn w.1 _) m.le) (sqrt_nonneg _)
  filter_upwards [s.good,s.pos,scale_range s.scale,
    q.eventually (Ioi_mem_nhds ((div_lt_one p).mpr c)),
    q.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i w m u l v
  have t := w.2.2
  have k : a*layerScale (K i) ≤ R*distanceScale (K i) := by
    have y := (div_lt_div_iff₀ p u.1).mp (show a/R < _ from l)
    linarith only [y]
  have z : layerScale (K i) ≤ 4*√(d (K i)) := by
    have y := (lt_div_iff₀ u.1).mp (show 1/2 < _ from v)
    rw [distanceScale,sqrt_mul (by norm_num)] at y
    linarith only [y,mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num) (sqrt_nonneg (d (K i)))]
  have e := u.1
  rw [tailFraction,div_div,← mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_right (tail_anti w.1 k) (mul_pos m (sqrt_pos.mpr t)).le)
  rw [div_le_div_iff₀ (mul_pos m (sqrt_pos.mpr t)) (by positivity)]
  have y : layerScale (K i)^3 ≤ 8*(sectorMass (K i)*√(d (K i))) := by
    rw [layer_mass w.1]
    linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (layerScale (K i))),
      mul_le_mul_of_nonneg_right kappa_half (mul_nonneg (sq_nonneg (layerScale (K i))) (sqrt_nonneg (d (K i))))]
  exact (mul_le_mul_of_nonneg_left y (tail_nn w.1 _)).trans_eq (by ring)

def testCoeff (R : ℝ) := R^3 - R*(1+kappa)*kappa-42*R*(kappa*R^2-kappa)
lemma test_one : testCoeff 1 = gamma := by unfold testCoeff; linarith only [gamma_identity]

lemma Small.sufficient (s : Small F K) (h : Thin F K) :
    Tendsto (fun i => gain (K i)) F (𝓝 beta) := by
  apply s.of_linear_gain
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have e : Tendsto testCoeff (𝓝[>] 1) (𝓝 gamma) := by
      rw [← test_one]
      exact (show Continuous testCoeff by unfold testCoeff; fun_prop).continuousWithinAt
    obtain ⟨R,p,q⟩ := ((show ∀ᶠ R in 𝓝[>] (1:ℝ), 1 < R from self_mem_nhdsWithin).and
      (e.eventually (Ioi_mem_nhds hb))).exists
    have a := tendsto_nhds_of_tendsto_nhdsWithin s.scale
    have v := h R p
    have z := ((tendsto_const_nhds (x:=testCoeff R)).sub
      ((tendsto_const_nhds (x:=R^2*kappa+5*R^4)).mul a)).sub
      ((((tendsto_const_nhds (x:=42*R)).mul a).add_const 1).mul v)
    rw [mul_zero,sub_zero,mul_zero,sub_zero] at z
    have u : 0 < R := by linarith
    filter_upwards [z.eventually (Ioi_mem_nhds (show b < testCoeff R from q)),s.good,
      scale_range s.scale,s.scale.eventually (Ioo_mem_nhdsGT
        (div_pos (half_pos L_pos) u))] with i l w r y
    have t := r.1
    have j : R*layerScale (K i) ∈ halfSector :=
      ⟨by positivity,by linarith [(lt_div_iff₀ u).mp y.2]⟩
    have m := tail_test w.1 w.2.1 j
    rw [layer_mass w.1] at m
    apply lt_of_lt_of_le (show b < testCoeff R - (R^2*kappa+5*R^4)*layerScale (K i) -
      (42*R*layerScale (K i)+1)*(tailWeight (K i) (R*layerScale (K i))/layerScale (K i)^3) from l)
    rw [gain_eq w.1 w.2.1,le_div_iff₀ (by positivity),sub_mul,mul_assoc _ (_ / _),
      div_mul_cancel₀ _ (by positivity)]
    unfold testCoeff
    linarith only [m]
  · intro b hb
    let δ := (b-gamma)/4000
    have p : 0 < δ := by unfold δ; linarith
    filter_upwards [s.good,s.scale.eventually (scale_exists p)] with i w y
    obtain ⟨ρ,u⟩ := y
    obtain ⟨a,c,d,j,_⟩ := green_representation w.1 w.2.1
    have v := cubic_bound a c d j u (layer_sq w.1)
    rw [← actual_D w.1 w.2.1,← area_excess w.1 w.2.1] at v
    exact ((div_le_iff₀ (pow_pos u.pos 3)).mpr v).trans_lt (by unfold δ; linarith)

end Reuleaux
