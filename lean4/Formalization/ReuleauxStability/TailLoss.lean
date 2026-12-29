import Formalization.ReuleauxStability.TailGain

/-! §5, lines 671–677. Use the single-kernel bound on the remainder.
The loss holds without passing to limits of the two incident weights. -/
noncomputable section
namespace Reuleaux
open Real MeasureTheory Set Filter
open scoped Topology

variable {μ ν ξ α β σ : Measure ℝ} {A : Body} {R δ c : ℝ}

private lemma split_measure (h : μ ≤ box L) (e : α ≤ μ) :
    μ-α ≤ box L ∧ v (μ-α)+v α = v μ ∧ W (μ-α)+W α = W μ := by
  have := cap_finite (e.trans h)
  have a := (sub_cap e h).trans h
  exact ⟨a,(add_v a (e.trans h)).symm.trans (congrArg v (Measure.sub_add_cancel_of_le e)),
    (add_W a (e.trans h)).symm.trans (congrArg W (Measure.sub_add_cancel_of_le e))⟩

lemma fit_submeasure (h : μ ≤ box L) (k : ν ≤ box L) (l : ξ ≤ box L)
    (a : α ≤ μ) (b : β ≤ ν) (d : σ ≤ ξ) :
    leading*D (v μ) (v ν) (v ξ) - M μ ν ξ ≤
      leading*D (v α) (v β) (v σ) - M α β σ := by
  obtain ⟨i,x,g⟩ := split_measure h a
  obtain ⟨j,y,m⟩ := split_measure k b
  obtain ⟨o,z,n⟩ := split_measure l d
  have f := green_fit i j o
  have e := (f.subadd (green_fit (a.trans h) (b.trans k) (d.trans l))).trans
    (add_le_add_left f.bound _)
  rw [x,y,z] at e
  have t := mul_le_mul_of_nonneg_left e leading_pos.le
  rw [mul_add,← mul_assoc,leading_mul,one_mul] at t
  unfold M at t ⊢
  linarith only [t,g,m,n]

private lemma kept_le {u : ℝ} (a : α ≤ outside μ u) : core μ u+α ≤ μ :=
  (add_le_add_right a (core μ u)).trans_eq (Measure.restrict_add_restrict_compl measurableSet_Iic)

lemma Retained.transfer (r : Retained A R α ν β) (w : UnitWidth A) (n : Nodes A)
    (p : 0 < layerScale A) :
    linearGain A ≤ loss A/layerScale A^3 + retainedQuotient A R α ν β -
      (W α+W β+W ν)/layerScale A^3 := by
  let t := R*layerScale A
  have i : μ₀ A ≤ box L := w.defect_cap
  have k : μ₁ A ≤ box L := (w.rotate _).defect_cap
  have j : μ₂ A ≤ box L := (w.rotate _).defect_cap
  have e : rev (core (incident A) t + β) ≤ μ₂ A :=
    (Measure.map_mono (kept_le r.second) (show Measurable (fun x => L-x) by fun_prop)).trans_eq
      (rev_rev _)
  have m := fit_submeasure i k j (kept_le r.first) r.third e
  rw [M,M,rev_W,add_W (μ:=core (μ₀ A) t)
      (Measure.restrict_le_self.trans i) (r.first.trans (outside_cap i _)),
    add_W (μ:=core (incident A) t) (Measure.restrict_le_self.trans (incident_cap w))
      (r.second.trans (outside_cap (incident_cap w) _))] at m
  rw [linearGain,actual_D w n,(matched_slope w n).2.1,sectorMass,M]
  dsimp only [retainedQuotient]
  rw [← add_div,← sub_div,div_le_div_iff_of_pos_right (pow_pos p 3)]
  unfold t at m
  linarith only [m]

theorem tail_loss_finite (w : UnitWidth A) (n : Nodes A) (u : Window (layerScale A) δ)
    (p : 1 < R) (a : 0 < c) (b : c ≤ kappa/(4*S))
    (m : (1-δ/16)*layerScale A ≤ mass (core (μ₀ A) (layerScale A)))
    (o : (1-δ/16)*layerScale A ≤ mass (core (incident A) (layerScale A)))
    (y : c*layerScale A^3 ≤ tailWeight A (R*layerScale A)) :
    linearGain A ≤ gamma-c*(1-1/R)+232*δ := by
  have l := pow_pos u.pos 3
  obtain ⟨α,ν,β,r,e⟩ := retain_part (mul_pos a l) y (mul_le_mul_of_nonneg_right b l.le)
  have q := retained_finite w u p m o r
  have f := r.transfer w n u.pos
  rw [e,mul_div_cancel_right₀ _ l.ne'] at f
  have i : (W α/layerScale A^3+W β/layerScale A^3)/R ≤ c/R := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (zero_lt_one.trans p).le
    rw [div_le_iff₀ l,← e]
    exact le_add_of_nonneg_right (W_nonneg (r.third.trans (w.rotate _).defect_cap))
  have j : loss A/layerScale A^3 ≤ 2/3+32*δ := by
    rw [div_le_iff₀ l]
    linarith only [layer_loss_upper w rfl u.small,mul_le_mul_of_nonneg_left (u.tail w rfl m o) u.pos.le]
  have g : 2/3 + (1/3-B 1 1) = gamma := by
    rw [B_unit,leading_eq,kappa_S,S_eq,gamma]; ring
  rw [show c*(1-1/R) = c-c/R by ring]
  linarith only [f,q,i,j,g]

variable {ι : Type*} {F : Filter ι} {K : ι → Body}

/-- A fixed amount of tail weight at cubic scale forces the stated
strict loss, with the original distance in the gain. -/
theorem tail_loss (h : Small F K) (l : Selected F K (fun i => layerScale (K i)))
    (p : 1 < R) (a : 0 < c) (b : c ≤ kappa/(4*S))
    (y : ∀ᶠ i in F, c*layerScale (K i)^3 ≤ tailWeight (K i) (R*layerScale (K i))) :
    limsup (fun i => (layerGain (K i) : EReal)) F ≤ ((gamma-c*(1-1/R) : ℝ) : EReal) ∧
      gamma-c*(1-1/R) < gamma := by
  have q : 0 < 1-1/R := sub_pos.mpr ((div_lt_one (zero_lt_one.trans p)).mpr p)
  refine ⟨?_,sub_lt_self _ (mul_pos a q)⟩
  by_contra! t
  obtain ⟨z,i,j⟩ := EReal.lt_iff_exists_real_btwn.mp t
  have v := EReal.coe_lt_coe_iff.mp i
  let δ := min (1/10000) ((z-(gamma-c*(1-1/R)))/233)
  have d : 0 < δ := lt_min (by norm_num) (by linarith)
  have e : δ ≤ (z-(gamma-c*(1-1/R)))/233 := min_le_right ..
  apply j.not_ge
  refine limsup_le_of_le (h:=?_)
  filter_upwards [h.good,l.windows h d (min_le_left ..),y,h.error.eventually (Iio_mem_nhds d)]
    with k w f g u
  apply EReal.coe_le_coe_iff.mpr
  have r := tail_loss_finite w.1 w.2.1 f.1 p a b f.2.1 f.2.2 g
  have x : layerGain (K k) = linearGain (K k) +
      leading*(Reuleaux.d (K k)-linearDist (K k))/layerScale (K k)^3 := by
    rw [linearGain,layerGain,← add_div]; ring
  rw [x]
  exact (add_le_add r (le_of_lt u)).trans (by linarith only [e])

end Reuleaux
