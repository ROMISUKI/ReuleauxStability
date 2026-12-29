import Formalization.ReuleauxStability.Truncation

/-! The three braces of §5, equation `trunc`. An inactive node has
zero contribution. Only the two full limiting masses are known to be
equal; the positive first moments here are those of the truncations. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

def nodeTerm (μ ν : Measure ℝ) (R b : ℝ) :=
  (mass μ = 0 ∧ b = 0) ∨
  (0 < P (core μ R) ∧ 0 < P (core ν R) ∧
    ∃ X Y, Endpoint (core μ R) X ∧ Endpoint (core ν R) Y ∧
    b = (J (core μ R)+J (core ν R))/2 - (P (core μ R)+P (core ν R))*B X Y)

def LayerConvergence (K : ℕ → Body) (g : Fin 6 → ℝ → ℝ) :=
  ∀ i, LocalWeakStar (fun n => outward (six (K n) i) (layerScale (K n))) (g i)

def layerGain (A : Body) := (leading*d A-excess A)/layerScale A^3
def profileEnergy (g : Fin 6 → ℝ → ℝ) := ∑ i, I (distribution (g i))

variable {K : ℕ → Body} {g : Fin 6 → ℝ → ℝ} {i j : Fin 6}
  {R a b c δ : ℝ} {μ ν : Measure ℝ}

lemma LayerConvergence.tight (h : LayerConvergence K g) (s : Small atTop K) (i : Fin 6) :
    TightLayer (fun n => six (K n) i) (fun n => layerScale (K n)) (g i) :=
  ⟨local_layer_of_tests (s.good.mono fun _ w => six_half w.1 i) s.scale (h i),
    s.good.mono fun _ w => six_size w.1 i⟩

lemma positive_ray_moment (h : μ ≤ rayVolume) (f : Integrable (fun x => x) μ)
    (p : 0 < mass μ) : 0 < P μ := by
  have : NeZero μ := ⟨fun q => by simp [q,mass] at p⟩
  have a : ∀ᵐ x ∂μ, 0 < x := ae_mono h (ae_restrict_mem measurableSet_Ioi)
  have n : 0 ≤ᵐ[μ] (fun x => x) := a.mono fun _ w => w.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) ?_
  intro e
  obtain ⟨x,u,v⟩ := (a.and ((integral_eq_zero_iff_of_nonneg_ae n f).mp e.symm)).exists
  exact u.ne' v

lemma LayerConvergence.node_terms (h : LayerConvergence K g) (s : Small atTop K)
    (m : mass (distribution (g i)) = mass (distribution (g j))) :
    ∀ᶠ R in atTop, ∃ b, nodeTerm (distribution (g i)) (distribution (g j)) R b := by
  rcases (show 0 ≤ mass (distribution (g i)) from measureReal_nonneg).eq_or_lt with e|p
  · exact Eventually.of_forall fun _ => ⟨0,Or.inl ⟨e.symm,rfl⟩⟩
  have f := h.tight s i
  have k := h.tight s j
  have a := (h i).1.domination
  have b := (h j).1.domination
  have u := positive_ray_moment a f.integrable p
  have v := positive_ray_moment b k.integrable (p.trans_eq m)
  filter_upwards [f.first_moment.eventually (Ioi_mem_nhds u),
    k.first_moment.eventually (Ioi_mem_nhds v)] with R l r
  obtain ⟨X,x⟩ := endpoint_exists (ray_cut a R) l
  obtain ⟨Y,y⟩ := endpoint_exists (ray_cut b R) r
  exact ⟨_,Or.inr ⟨l,r,X,Y,x,y,rfl⟩⟩

lemma LayerConvergence.pair_bound (h : LayerConvergence K g) (s : Small atTop K)
    (t : nodeTerm (distribution (g i)) (distribution (g j)) R b) (p : 0 < δ) :
    ∀ᶠ n in atTop, pairQuotient (K n) i j R < b+δ := by
  rcases t with ⟨_,rfl⟩|⟨u,v,X,Y,x,y,rfl⟩
  · filter_upwards [s.good,scale_range s.scale] with n w l
    exact lt_of_le_of_lt (strip_nonpos (half_cap (six_half w.1 i))
      (half_cap (six_half w.1 j)) R l.1) (by linarith)
  have e := lemma_4_2 (h.tight s i).toLocalLayer (h.tight s j).toLocalLayer u v x y
  have f := eventually_lt_of_limsup_lt (e.trans_lt
    (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ p)))
  exact f.mono fun _ w => EReal.coe_lt_coe_iff.mp w

/-- The estimate for any admissible truncation, with the original
rigid-motion distance in the numerator. -/
theorem profile_truncation (s : Small atTop K) (h : LayerConvergence K g)
    (u : nodeTerm (distribution (g 0)) (distribution (g 5)) R a)
    (v : nodeTerm (distribution (g 2)) (distribution (g 1)) R b)
    (w : nodeTerm (distribution (g 4)) (distribution (g 3)) R c) :
    limsup (fun n => (layerGain (K n) : EReal)) atTop ≤
      ((profileEnergy g+a+b+c : ℝ) : EReal) := by
  have q := (layer_data_local s h).2.2.2.2.2
  have e := q.add s.error
  rw [add_zero,← profileEnergy] at e
  by_contra! r
  obtain ⟨z,i,j⟩ := EReal.lt_iff_exists_real_btwn.mp r
  let δ := (z-(profileEnergy g+a+b+c))/4
  have d : 0 < δ := by unfold δ; linarith only [EReal.coe_lt_coe_iff.mp i]
  apply j.not_ge
  refine limsup_le_of_le (h:=?_)
  filter_upwards [s.good,scale_range s.scale,e.eventually (Iio_mem_nhds (lt_add_of_pos_right _ d)),
    h.pair_bound s u d,h.pair_bound s v d,h.pair_bound s w d] with n k t m f l o
  apply EReal.coe_le_coe_iff.mpr
  have p := truncation_finite k.1 k.2.1 t.1 R
  have y : layerGain (K n) = linearGain (K n) +
      leading*(Reuleaux.d (K n)-linearDist (K n))/layerScale (K n)^3 := by
    rw [linearGain,layerGain,← add_div]; ring
  rw [y]
  change _ + _ < profileEnergy g+δ at m
  unfold δ at m f l o
  linarith only [p,m,f,l,o]

theorem eventual_profile_truncation (s : Small atTop K) (h : LayerConvergence K g) :
    ∀ᶠ R in atTop, ∃ a b c,
      nodeTerm (distribution (g 0)) (distribution (g 5)) R a ∧
      nodeTerm (distribution (g 2)) (distribution (g 1)) R b ∧
      nodeTerm (distribution (g 4)) (distribution (g 3)) R c ∧
      limsup (fun n => (layerGain (K n) : EReal)) atTop ≤
        ((profileEnergy g+a+b+c : ℝ) : EReal) := by
  obtain ⟨_,p,q,r,_⟩ := layer_data_local s h
  filter_upwards [h.node_terms s p,h.node_terms s q,h.node_terms s r] with R i j k
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  obtain ⟨c,w⟩ := k
  exact ⟨a,b,c,u,v,w,profile_truncation s h u v w⟩

end Reuleaux
