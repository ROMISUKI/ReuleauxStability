import Formalization.ReuleauxStability.LayerEndpoint

/-! Lemma 4.2. A second cut just inside each limiting endpoint supplies
the reserve required by the finite fit. Its weight cancels, so no
matching or equal-mass hypotheses are needed. -/
noncomputable section
namespace Reuleaux
open Real Set MeasureTheory Filter
open scoped Topology

def stripQuotient (μ ν : Measure ℝ) (R s : ℝ) :=
  let α := core μ (R*s)
  let β := core ν (R*s)
  (leading*D (v α) 0 (v (rev β)) - (W α+W β))/s^3

def stripBound (μ ν : Measure ℝ) (x y : ℝ) :=
  (J (core μ x)+J (core ν y))/2 - (P (core μ x)+P (core ν y))*B x y

variable {μ ν α β σ τ : Measure ℝ} {X Y x y R s T ρ : ℝ}

lemma strip_comparison (c : Cut μ α β X) (d : Cut ν σ τ Y)
    (p : 0 < X) (q : 0 < Y) (f : X ≤ ρ) (g : Y ≤ ρ) (r : ρ ≤ 1/8)
    (e : T = P α + P σ) (m : 8*ρ*T ≤ P α) (n : 8*ρ*T ≤ P σ)
    (l : 32*T ≤ mass β) (k : 32*T ≤ mass τ) :
    leading*D (v μ) 0 (v (rev ν)) - (W μ+W ν) ≤
      (J α+J σ)/2-T*B X Y+21*ρ^2*T := by
  have t : 0 ≤ T := e.symm ▸ add_nonneg (P_nonneg c.cap) (P_nonneg d.cap)
  have a : leading*E β = W β := by rw [E,← mul_assoc,leading_mul,one_mul]
  have b : leading*E τ = W τ := by rw [E,← mul_assoc,leading_mul,one_mul]
  have z := mul_le_mul_of_nonneg_left
    (adjacent_layers c d p q f g r e m n l k).bound leading_pos.le
  have h : leading*(T/2) = kappa*T := by rw [leading_eq]; ring
  unfold layerError at z
  linarith only [a,b,h,z,(c.weights f r).1,(d.weights g r).1,c.W_eq,d.W_eq,
    reduction_B p q T,congrArg (fun t => kappa*t) e,congrArg (fun t => ρ^2*t) e,
    mul_le_mul_of_nonneg_right leading_le (mul_nonneg (sq_nonneg ρ) t)]

lemma scaled_B (p : 0 < s) (x y : ℝ) : B (x*s) (y*s) = B x y*s := by
  have a := N_div (x*s) (y*s) p
  rw [mul_div_cancel_right₀ _ p.ne',mul_div_cancel_right₀ _ p.ne',eq_div_iff p.ne'] at a
  unfold B
  rw [← a]
  ring

def Ready (μ : Measure ℝ) (R x s T : ℝ) :=
  8*(R*s)*T ≤ P (core μ (x*s)) ∧
    32*T ≤ mass (core μ (R*s)) - mass (core μ (x*s))

lemma strip_finite (h : Half μ) (k : Half ν) (p : 0 < s)
    (q : R*s ∈ halfSector) (b : R*s ≤ 1/8) (i : 0 < x) (j : 0 < y)
    (f : x ≤ R) (g : y ≤ R) (e : T = P (core μ (x*s))+P (core ν (y*s)))
    (m : Ready μ R x s T) (n : Ready ν R y s T) :
    stripQuotient μ ν R s ≤
      (J (core μ (x*s))/s^3+J (core ν (y*s))/s^3)/2 -
      T/s^2*B x y+21*R^2*s*(T/s^2) := by
  have a := mul_le_mul_of_nonneg_right f p.le
  have z := mul_le_mul_of_nonneg_right g p.le
  have c := cut_at (μ:=core μ (R*s)) (Measure.restrict_le_self.trans h)
    (show x*s ∈ halfSector from ⟨(mul_pos i p).le,a.trans q.2⟩)
  have d := cut_at (μ:=core ν (R*s)) (Measure.restrict_le_self.trans k)
    (show y*s ∈ halfSector from ⟨(mul_pos j p).le,z.trans q.2⟩)
  rw [core_core μ a] at c
  rw [core_core ν z] at d
  have v := strip_comparison c d (mul_pos i p) (mul_pos j p) a z b e m.1 n.1
    (by linarith only [m.2,c.mass_eq]) (by linarith only [n.2,d.mass_eq])
  rw [scaled_B p] at v
  apply (div_le_div_of_nonneg_right v (pow_nonneg p.le 3)).trans_eq
  field_simp

variable {u v : ℕ → Measure ℝ} {r t : ℕ → ℝ} {a b : ℝ → ℝ}

lemma LocalLayer.ready (h : LocalLayer u r a) (l : Tendsto (fun n => t n/r n^2) atTop (𝓝 T))
    (p : 0 < P (core (distribution a) x))
    (e : mass (core (distribution a) x) < mass (core (distribution a) R)) :
    ∀ᶠ i in atTop, Ready (u i) R x (r i) (t i) := by
  have z := tendsto_nhds_of_tendsto_nhdsWithin h.scale
  have i := ((z.const_mul R).const_mul 8).mul l
  have j := (z.const_mul 32).mul l
  rw [mul_zero,mul_zero,zero_mul] at i
  rw [mul_zero,zero_mul] at j
  filter_upwards [i.eventually_lt (h.P_limit x) p,
    j.eventually_lt ((h.mass_limit R).sub (h.mass_limit x)) (sub_pos.mpr e),
    scale_range h.scale] with n m l₁ y
  have q := y.1
  constructor
  · rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (pow_pos q 2)] at m
    exact m.le
  · rw [← sub_div,← mul_div_assoc,div_lt_div_iff₀ (pow_pos q 2) q] at l₁
    apply le_of_mul_le_mul_right _ (pow_pos q 2)
    linarith only [l₁]

lemma strip_interior (h : LocalLayer u r a) (k : LocalLayer v r b)
    (i : 0 < x) (j : 0 < y) (f : x ≤ R) (g : y ≤ R)
    (p : 0 < P (core (distribution a) x)) (q : 0 < P (core (distribution b) y))
    (m : mass (core (distribution a) x) < mass (core (distribution a) R))
    (n : mass (core (distribution b) y) < mass (core (distribution b) R))
    {z : ℝ} (w : stripBound (distribution a) (distribution b) x y < z) :
    ∀ᶠ i in atTop, stripQuotient (u i) (v i) R (r i) < z := by
  let T := fun i => P (core (u i) (x*r i))+P (core (v i) (y*r i))
  have l : Tendsto (fun n => T n/r n^2) atTop
      (𝓝 (P (core (distribution a) x)+P (core (distribution b) y))) := by
    simp only [T,add_div]
    exact (h.P_limit x).add (k.P_limit y)
  have d := tendsto_nhds_of_tendsto_nhdsWithin h.scale
  have y₁ := ((((h.J_limit x).add (k.J_limit y)).div_const 2).sub (l.mul_const (B x y))).add
    ((d.const_mul (21*R^2)).mul l)
  rw [mul_zero,zero_mul,add_zero] at y₁
  filter_upwards [y₁.eventually (Iio_mem_nhds w),h.half,k.half,h.ready l p m,k.ready l q n,
    scaled_inside h.scale (i.le.trans f)] with o a₁ a₂ a₃ a₄ a₅ a₆
  exact (strip_finite a₂ a₃ a₆.1 a₆.2.1 a₆.2.2 i j f g rfl a₄ a₅).trans_lt a₁

theorem lemma_4_2 (h : LocalLayer u r a) (k : LocalLayer v r b)
    (p : 0 < P (core (distribution a) R)) (q : 0 < P (core (distribution b) R))
    (e : Endpoint (core (distribution a) R) X) (d : Endpoint (core (distribution b) R) Y) :
    limsup (fun n => (stripQuotient (u n) (v n) R (r n) : EReal)) atTop ≤
      ((J (core (distribution a) R)+J (core (distribution b) R))/2 -
        (P (core (distribution a) R)+P (core (distribution b) R))*B X Y : ℝ) := by
  have a₁ := h.weak.1.domination
  have b₁ := k.weak.1.domination
  have ax := endpoint_P a₁ e
  have by' := endpoint_P b₁ d
  have c : Tendsto (fun t => B (X-t) (Y-t)) (𝓝[>] 0) (𝓝 (B X Y)) := by
    have j : Continuous (fun t => B (X-t) (Y-t)) := by unfold B N; fun_prop
    simpa only [sub_zero] using (j.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have l := (((endpoint_J a₁ e).add (endpoint_J b₁ d)).div_const 2).sub ((ax.add by').mul c)
  by_contra! w
  obtain ⟨z,m,n⟩ := EReal.lt_iff_exists_real_btwn.mp w
  have t := l.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp m))
  obtain ⟨δ,l₁,l₂,l₃,l₄,l₅⟩ := (t.and ((ax.eventually (Ioi_mem_nhds p)).and
    ((by'.eventually (Ioi_mem_nhds q)).and ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 X from
      Ioo_mem_nhdsGT (e.pos p)).and (Ioo_mem_nhdsGT (d.pos q)))))).exists
  have i : X-δ < X := sub_lt_self _ l₄.1
  have j : Y-δ < Y := sub_lt_self _ l₅.1
  have u₁ := strip_interior h k (sub_pos.mpr l₄.2) (sub_pos.mpr l₅.2)
    (i.le.trans (e.2 (ray_cut a₁ R))) (j.le.trans (d.2 (ray_cut b₁ R))) l₂ l₃
    (e.reserve_mass a₁ i) (d.reserve_mass b₁ j) (z:=z) l₁
  exact n.not_ge (limsup_le_of_le (h:=u₁.mono fun _ s => EReal.coe_le_coe_iff.mpr s.le))

end Reuleaux
