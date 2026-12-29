import Formalization.ReuleauxStability.Main
import Formalization.ReuleauxStability.Directions

/-! The two scales in Theorem 5.2 and the quantitative choice of a node. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

def layerScale (K : Body) := √(2*S*sectorMass K)
def distanceScale (K : Body) := √(2*d K)
def linearGain (K : Body) := (leading*linearDist K-excess K)/layerScale K^3
def nodeMass (K : Body) := min (mass (left (μ₀ K))) (mass (right (μ₂ K)))
def Relabel (K T : Body) := T = K ∨ T = arc₂ K ∨ T = arc₂ (arc₂ K)

variable {A T : Body}

lemma Relabel.data (r : Relabel A T) (h : UnitWidth A) (n : Nodes A) :
    UnitWidth T ∧ Nodes T ∧ sectorMass T = sectorMass A ∧ d T = d A ∧ excess T = excess A := by
  rcases r with rfl|rfl|rfl
  · exact ⟨h,n,rfl,rfl,rfl⟩
  · exact ⟨h.rotate _,cycle_nodes h n,cycle_mass A,orbit_invariant _ _ _,moved_excess ..⟩
  exact ⟨(h.rotate _).rotate _,cycle_nodes (h.rotate _) (cycle_nodes h n),
    (cycle_mass _).trans (cycle_mass _),(orbit_invariant _ _ _).trans (orbit_invariant _ _ _),
    (moved_excess ..).trans (moved_excess ..)⟩

lemma best_node (A : Body) : ∃ T, Relabel A T ∧
    ∀ B, Relabel A B → nodeMass B ≤ nodeMass T := by
  classical
  let s : Finset Body := {A,arc₂ A,arc₂ (arc₂ A)}
  have e (T : Body) : T ∈ s ↔ Relabel A T := by simp [s,Relabel]
  obtain ⟨T,t,b⟩ := s.exists_max_image nodeMass ⟨A,(e _).mpr (.inl rfl)⟩
  exact ⟨T,(e _).mp t,fun B a => b B ((e _).mpr a)⟩

lemma layer_sq (h : UnitWidth A) : layerScale A^2 = 2*S*sectorMass A :=
  sq_sqrt (mul_nonneg (by linarith [S_pos]) (sectorMass_nonneg h))

lemma layer_mass (h : UnitWidth A) : sectorMass A = kappa*layerScale A^2 := by
  rw [layer_sq h,kappa]; have := S_pos; field_simp

structure Small {ι : Type*} (F : Filter ι) (K : ι → Body) : Prop where
  good : ∀ᶠ i in F, UnitWidth (K i) ∧ Nodes (K i) ∧ 0 < d (K i)
  small : Tendsto (fun i => sectorMass (K i)) F (𝓝 0)

variable {ι : Type*} {F : Filter ι} {K : ι → Body}

lemma Small.pos (s : Small F K) : ∀ᶠ i in F, 0 < sectorMass (K i) := by
  filter_upwards [s.good] with i hi
  obtain ⟨w,n,a⟩ := hi
  exact pos_of_mul_pos_right ((a.trans_le (d_le_dist _)).trans_le (matched_dist_bound w n))
    (by linarith [S_pos])

lemma Small.d_zero (s : Small F K) : Tendsto (fun i => d (K i)) F (𝓝 0) := by
  have u := (tendsto_const_nhds (x:=1+S)).mul s.small
  rw [mul_zero] at u
  exact tendsto_const_nhds.squeeze' u (Eventually.of_forall fun _ => d_nonneg _)
    (s.good.mono fun _ h => (d_le_dist _).trans (matched_dist_bound h.1 h.2.1))

lemma Small.scale (s : Small F K) : Tendsto (fun i => layerScale (K i)) F (𝓝[>] 0) := by
  have b : Tendsto (fun i => layerScale (K i)) F (𝓝 0) := by
    simpa [layerScale] using ((tendsto_const_nhds (x:=2*S)).mul s.small).sqrt
  exact tendsto_nhdsWithin_iff.mpr ⟨b,s.pos.mono fun _ p =>
    sqrt_pos.mpr (mul_pos (by linarith [S_pos]) p)⟩

lemma Small.error (s : Small F K) :
    Tendsto (fun i => leading*(d (K i)-linearDist (K i))/layerScale (K i)^3) F (𝓝 0) := by
  obtain ⟨C,p,l⟩ := fixed_linearization
  have r := (tendsto_const_nhds (x:=leading*C*((1+S)*kappa)^2)).mul
    (tendsto_nhds_of_tendsto_nhdsWithin s.scale)
  rw [mul_zero] at r
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' r (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [s.good,s.scale.eventually self_mem_nhdsWithin] with i hi a
  obtain ⟨w,n,_⟩ := hi
  have q : 0 < layerScale (K i) := a
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < layerScale (K i)^3),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos leading_pos]
  have b := matched_dist_bound w n
  rw [layer_mass w] at b
  exact (mul_le_mul_of_nonneg_left ((l _ w n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg b 2) p.le)) leading_pos.le).trans_eq
      (by ring)

lemma Small.ratio (s : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta)) :
    Tendsto (fun i => distanceScale (K i)/layerScale (K i)) F (𝓝 1) := by
  have a := (matched_limits (s.good.and s.pos |>.mono
    fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩) s.small).1
  have r : Tendsto (fun i => excess (K i)/d (K i)) F (𝓝 leading) := by
    have e := (tendsto_const_nhds (x:=leading)).sub (g.mul s.d_zero.sqrt)
    rw [sqrt_zero,mul_zero,sub_zero] at e
    apply e.congr'
    filter_upwards [s.good] with i hi
    have p := hi.2.2
    have u := sqrt_pos.mpr p
    rw [gain,pow_succ _ 2,sq_sqrt p.le]
    field_simp
    ring
  have b := (a.div r leading_pos.ne').sqrt
  rw [div_self leading_pos.ne',sqrt_one] at b
  apply b.congr'
  filter_upwards [s.good] with i hi
  have p := hi.2.2
  have u : excess (K i) ≠ 0 := fun e => p.ne' ((blaschke_lebesgue hi.1).2.mp e)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_left₀ _ _ u,distanceScale,layerScale,← sqrt_div (by positivity),
    mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma Small.linear_gain (s : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta)) :
    Tendsto (fun i => linearGain (K i)) F (𝓝 gamma) := by
  have r := ((g.mul ((s.ratio g).pow 3)).div_const (√2^3)).sub s.error
  have a : 0 < √2 := by positivity
  rw [one_pow,mul_one,sub_zero,beta,mul_div_cancel_left₀ _ (by positivity)] at r
  apply r.congr'
  filter_upwards [s.good,s.scale.eventually self_mem_nhdsWithin] with i hi p
  have b : 0 < layerScale (K i) := p
  have t := hi.2.2
  rw [gain,distanceScale,sqrt_mul (by norm_num),div_pow,mul_pow,linearGain]
  field_simp
  ring

lemma Small.chosen (s : Small F K) (g : Tendsto (fun i => gain (K i)) F (𝓝 beta))
    {T : ι → Body} (best : ∀ i B, Relabel (K i) B → nodeMass B ≤ nodeMass (T i))
    {θ : ℝ} (hθ : 0 < θ) (q : θ ≤ 1) :
    ∀ᶠ i in F, (1-θ)*layerScale (K i) < nodeMass (T i) := by
  have a : reduced θ < gamma := by
    unfold reduced
    linarith only [mul_pos gamma_pos (pow_pos hθ 2)]
  let δ := (gamma-reduced θ)/4000
  have b : 0 < δ := by unfold δ; linarith
  have t : reduced θ+1866*δ < gamma := by unfold δ; linarith
  filter_upwards [s.good,s.scale.eventually (scale_exists b),
    (s.linear_gain g).eventually (Ioi_mem_nhds t)] with i hi h m
  obtain ⟨w,n,_⟩ := hi
  obtain ⟨ρ,r⟩ := h
  obtain ⟨u,v',l,j,_⟩ := green_representation w n
  by_contra! e
  have x := (best i (arc₂ (K i)) (.inr (.inl rfl))).trans e
  have y := (best i (arc₂ (arc₂ (K i))) (.inr (.inr rfl))).trans e
  have e₀ := (best i (K i) (.inl rfl)).trans e
  obtain ⟨a₀,a₁,a₂⟩ := cycle_measures (K i)
  obtain ⟨b₀,_,b₂⟩ := cycle_measures (arc₂ (K i))
  rw [nodeMass,a₀,a₂] at x
  rw [nodeMass,b₀,b₂,a₂,a₁] at y
  have c := cubic_gap u v' l j r (layer_sq w) ⟨hθ.le,q⟩ (.inr e₀) (.inr y) (.inr x)
  rw [← actual_D w n,← area_excess w n] at c
  exact (show reduced θ+1866*δ < linearGain (K i) from m).not_ge
    ((div_le_iff₀ (pow_pos r.pos 3)).mpr c)

end Reuleaux
