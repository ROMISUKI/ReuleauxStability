import Formalization.ReuleauxStability.RetainedTail
import Formalization.ReuleauxStability.TruncatedProfiles

/-! §5, equations `tailgain` and the loss following it. Only the
two incident extra weights enter the estimate for the retained data. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {ι : Type*} {F : Filter ι} {K : ι → Body}
  {α ν β : ι → Measure ℝ} {R δ l₁ l₂ : ℝ}

lemma Selected.windows (l : Selected F K (fun i => layerScale (K i))) (h : Small F K)
    (p : 0 < δ) (q : δ ≤ 1/10000) :
    ∀ᶠ i in F, Window (layerScale (K i)) δ ∧
      (1-δ/16)*layerScale (K i) ≤ mass (core (μ₀ (K i)) (layerScale (K i))) ∧
      (1-δ/16)*layerScale (K i) ≤ mass (core (incident (K i)) (layerScale (K i))) := by
  have a := core_fill (h.good.mono fun _ w => front_cap w.1) l.1 h.scale p
  have b := core_fill (h.good.mono fun _ w => back_cap w.1) l.2.1 h.scale p
  filter_upwards [h.good,scale_range h.scale,a,b,h.scale.eventually
    (Ioo_mem_nhdsGT (show 0 < δ^2/1000 by positivity))] with i w t m n z
  refine ⟨⟨t.1,t.2.1,p,q,by linarith [z.2]⟩,?_,?_⟩
  · exact m.trans (full_core_mass
      (show front (K i) ≤ μ₀ (K i) from Measure.restrict_le_self) w.1.defect_cap _)
  exact n.trans (full_core_mass (show rear (K i) ≤ incident (K i) from
    Measure.map_mono Measure.restrict_le_self (by fun_prop)) (incident_cap w.1) _)

theorem tailgain (h : Small F K) (l : Selected F K (fun i => layerScale (K i))) (p : 1 < R)
    (e : ∀ᶠ i in F, Retained (K i) R (α i) (ν i) (β i))
    (a : Tendsto (fun i => W (α i)/layerScale (K i)^3) F (𝓝 l₁))
    (b : Tendsto (fun i => W (β i)/layerScale (K i)^3) F (𝓝 l₂)) :
    limsup (fun i => (retainedQuotient (K i) R (α i) (ν i) (β i) : EReal)) F ≤
      ((1/3-B 1 1+(l₁+l₂)/R : ℝ) : EReal) := by
  by_contra! t
  obtain ⟨y,i,j⟩ := EReal.lt_iff_exists_real_btwn.mp t
  have v := EReal.coe_lt_coe_iff.mp i
  let δ := min (1/10000) ((y-(1/3-B 1 1+(l₁+l₂)/R))/400)
  have d : 0 < δ := lt_min (by norm_num) (by linarith)
  have u : 1/3-B 1 1+200*δ+(l₁+l₂)/R < y := by
    linarith only [v,show δ ≤ (y-(1/3-B 1 1+(l₁+l₂)/R))/400 from min_le_right ..]
  have r := (tendsto_const_nhds (x:=1/3-B 1 1+200*δ)).add ((a.add b).div_const R)
  apply j.not_ge
  refine limsup_le_of_le (h:=?_)
  filter_upwards [h.good,l.windows h d (min_le_left ..),e,r.eventually (Iio_mem_nhds u)]
    with k w f g q
  exact EReal.coe_le_coe_iff.mpr ((retained_finite w.1 f.1 p f.2.1 f.2.2 g).trans (le_of_lt q))

end Reuleaux
