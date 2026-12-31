/-
Le Chen. The edge, module 14: E:power-edge-rewards with the constant
before the fraction; the separation is read on the scale α r.
-/
module

public import TetrominoDeposition.Mix.Edge.Age
public import TetrominoDeposition.Mix.Edge.Paired
public import TetrominoDeposition.Cell.Edge.Rewards

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

/-- The weight 1 + x at a state, x = (b − a)/r. -/
def wt (α : unitInterval) (r : Time) (z : PState) : ℝ := 1 + |((z.2.1 - z.1 : ℤ) : ℝ)| / (α * r)

lemma wt_meas (α : unitInterval) (r : Time) : Measurable (wt α r) := by
  have h := (measurable_of_countable fun d : ℤ => 1 + |(d : ℝ)| / (α * r)).comp dsite_meas
  exact h

lemma wt_nn (α : unitInterval) (r : Time) (z : PState) : 0 ≤ wt α r z := by
  unfold wt
  have : (0:ℝ) ≤ (α:ℝ) := α.2.1
  positivity

open Classical

/-- The weighted event term, read on the film after the cut and on the film. -/
lemma ev_int (hcP : MarkedClocks α P frames flags) {r : Time} (h1 : 1 ≤ (α:ℝ) * r) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun f => if evX r A s₀ (winsAt r N 0 f) c n j then
        wt α r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) P ∧
      Integrable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt α r (pchain r A s₀ (gwin r j G) c j)) P ∧
      ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
          wt α r (pchain r A s₀ (gwin r j G) c j) ∂P =
        ∫ f, (if evX r A s₀ (winsAt r N 0 f) c n j then
          wt α r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) ∂P := by
  have hb := back_eq r A s₀ c hn 0 hj (wt α r)
  have hgm := back_meas r A s₀ c n j (wt_meas α r)
  have hd := (dgap hcP (phys_ge h1) A s₀ c N 0 (hj.trans hn)).1
  have iF : Integrable (fun f => if evX r A s₀ (winsAt r N 0 f) c n j then
      wt α r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) P := by
    refine ((integrable_const (1:ℝ)).add (hd.abs.div_const ((α:ℝ) * r))).mono' ?_
      (ae_of_all _ fun f => ?_)
    · rw [hb]; exact (hgm.comp (late_meas _)).aestronglyMeasurable
    · by_cases hev : evX r A s₀ (winsAt r N 0 f) c n j
      · simp only [hev, ↓reduceIte]
        rw [Real.norm_eq_abs, abs_of_nonneg (wt_nn α r _)]
        exact le_refl _
      · simp only [hev, ↓reduceIte, norm_zero]
        exact add_nonneg zero_le_one (div_nonneg (abs_nonneg _)
            (mul_nonneg α.2.1 (NNReal.coe_nonneg r)))
  have iG : Integrable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
      wt α r (pchain r A s₀ (gwin r j G) c j)) P := by
    have h := (late_mp hcP (cutT r N 0 j)).integrable_comp hgm.aestronglyMeasurable
    rw [← hb] at h
    exact h.1 iF
  refine ⟨iF, iG, ?_⟩
  rw [hb]
  exact (mp_integral (late_mp hcP _) hgm).symm

/-- The sum over the cut: Σ_j E[1{τ ∧ n = j} (1 + x_j)] = 1 + E x_n = 1 + x_0. -/
lemma ev_sum (hcP : MarkedClocks α P frames flags) {r : Time} (h1 : 1 ≤ (α:ℝ) * r) (A : ℝ)
    (s₀ : PState) (h0 : s₀.1 ≤ s₀.2.1) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) :
    ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt α r (pchain r A s₀ (gwin r j G) c j) ∂P =
      1 + ((s₀.2.1 - s₀.1 : ℤ) : ℝ) / (α * r) := by
  have hj : ∀ j ∈ range (n + 1), j ≤ n := fun j hj => Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_congr rfl fun j hj' => (ev_int hcP h1 A s₀ c hn (hj j hj')).2.2,
    ← integral_finsetSum _ fun j hj' => (ev_int hcP h1 A s₀ c hn (hj j hj')).1]
  have hd := dgap hcP (phys_ge h1) A s₀ c N 0 hn
  have e : ∀ᵐ f ∂P, (∑ j ∈ range (n + 1), if evX r A s₀ (winsAt r N 0 f) c n j then
      wt α r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) =
      1 + (((pchain r A s₀ (winsAt r N 0 f) c n).2.1 -
        (pchain r A s₀ (winsAt r N 0 f) c n).1 : ℤ) : ℝ) / (α * r) := by
    filter_upwards [order_ae hcP r A s₀ c N n 0 h0] with f hf
    rw [sum_ev r A s₀ (winsAt r N 0 f) c n (fun _ z => wt α r z),
      ← pchain_cutJ r A s₀ (winsAt r N 0 f) c n]
    unfold wt
    rw [abs_of_nonneg]
    have h := hf n le_rfl
    exact_mod_cast sub_nonneg.mpr h
  rw [integral_congr_ae e, integral_add (integrable_const _) (hd.1.div_const _), integral_const,
    integral_div, hd.2]
  simp

/-- The cut terms averaged over the age grid, with E:power-edge-age at offset (N − j) r. -/
lemma bot_avg (hcP : MarkedClocks α P frames flags) (hα : 0 < (α:ℝ)) {r : Time}
    (h1 : 1 ≤ (α:ℝ) * r) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) {j : ℕ}
    (hj : j ≤ n) {n' : ℕ} (hpos : (0:ℝ) < n') {K₁ : ℝ}
    (hb : ∀ x : ℤ, (∑ k ∈ range n', ∫ f, |prof (Cell.Edge.age (((N - j : ℕ) : ℝ≥0) * r) r k) x f -
        prof (Cell.Edge.age (((N - j : ℕ) : ℝ≥0) * r) r k) (0:ℤ) f| ∂P) / n' ≤
        K₁ * (1 + |(x:ℝ) - ((0:ℤ):ℝ)| / (α * r))) :
    ∑ k ∈ range n', ∫ G, (evSet r A s₀ c n j).indicator 1 G *
        gap P (cutT r N ((k : ℝ≥0) * r) j)
          ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂P ≤
      n' * K₁ * ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt α r (pchain r A s₀ (gwin r j G) c j) ∂P := by
  rw [← integral_finsetSum _ fun k _ => bot_int hcP hα r A s₀ c n j _, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => bot_int hcP hα r A s₀ c n j _)
    ((ev_int hcP h1 A s₀ c hn hj).2.1.const_mul _) fun G => ?_
  by_cases hG : G ∈ evSet r A s₀ c n j
  · simp only [Set.indicator_of_mem hG, Pi.one_apply, one_mul, cutT_age]
    have h := hb ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1)
    rw [div_le_iff₀ hpos] at h
    simp only [Int.cast_zero, sub_zero] at h
    unfold wt
    calc _ ≤ _ := h
      _ = _ := by ring
  · simp only [Set.indicator_of_notMem hG, zero_mul, sum_const_zero, mul_zero, le_refl]

/-- E:power-edge-rewards before scaling, from an age bound at the length r. -/
theorem rewards_le {ε K T : ℝ} (E : Triple α P ε K T) {C : ℝ} {r : Time}
    (hage : ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y : ℤ,
      (∑ k ∈ range n, ∫ f, |prof (Cell.Edge.age b r k) x f -
          prof (Cell.Edge.age b r k) y f| ∂P) / n ≤
        C * Mu α K r * (1 + |(x:ℝ) - y| / (α * r)))
    (h1 : 1 ≤ (α:ℝ) * r) (A : ℝ) (s₀ : PState)
    (h0 : s₀.2.2 = 0) (hab : s₀.1 ≤ s₀.2.1) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) :
    ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P ≤
      2 * (C * Mu α K r) * (1 + ((s₀.2.1 - s₀.1 : ℤ) : ℝ) / (α * r)) +
        2 * n * ((r:ℝ) * v0 P - ∫ f, prof r 0 f ∂P) := by
  have hcP := E.clocks
  have hα := E.pos
  set K₁ := C * Mu α K r with hK
  set d0 : ℝ := ((s₀.2.1 - s₀.1 : ℤ) : ℝ) with hd0def
  have hd0 : 0 ≤ d0 := by
    rw [hd0def]; exact_mod_cast sub_nonneg.mpr hab
  have hrpos : 0 < r := by
    have : (0:ℝ) < r := by linarith [phys_ge h1]
    exact_mod_cast this
  have hev : ∀ᶠ n' : ℕ in atTop, ∀ j ∈ range (n + 1), ∀ x : ℤ,
      (∑ k ∈ range n', ∫ f, |prof (Cell.Edge.age (((N - j : ℕ) : ℝ≥0) * r) r k) x f -
        prof (Cell.Edge.age (((N - j : ℕ) : ℝ≥0) * r) r k) (0:ℤ) f| ∂P) / n' ≤
        K₁ * (1 + |(x:ℝ) - ((0:ℤ):ℝ)| / (α * r)) := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨n₀, hn₀⟩ := hage (((N - j : ℕ) : ℝ≥0) * r)
    exact eventually_atTop.2 ⟨n₀, fun n' hn' x => hn₀ n' hn' x 0⟩
  have hlim : Tendsto (fun n' : ℕ => 2 * K₁ * (1 + d0 / (α * r)) +
      ∑ i ∈ range n, 2 * ((∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
        ∫ f, prof (tau r N i) 0 f ∂P) / n' - ∫ f, prof r 0 f ∂P)) atTop
      (𝓝 (2 * K₁ * (1 + d0 / (α * r)) + 2 * n * ((r:ℝ) * v0 P -
        ∫ f, prof r 0 f ∂P))) := by
    have hs := tendsto_finsetSum (range n) fun i _ =>
      ((drift_film hcP hα (tau r N i) hrpos).sub
        (tendsto_const_nhds (x := ∫ f, prof r 0 f ∂P))).const_mul 2
    have h2 := (tendsto_const_nhds (x := 2 * K₁ * (1 + d0 / (α * r)))).add hs
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    convert h2 using 2
    unfold v0
    ring
  refine ge_of_tendsto hlim ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n' hb hn1
  have hpos : (0:ℝ) < n' := by exact_mod_cast hn1
  have hL : ∀ k : ℕ, ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P =
      ∫ f, |(pchain r A s₀ (winsAt r N ((k : ℝ≥0) * r) f) c n).2.2| ∂P := fun k =>
    (lhs_eq hcP r A s₀ c hn 0).trans (lhs_eq hcP r A s₀ c hn _).symm
  have hstep : n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P ≤
      ∑ k ∈ range n', (gap P (cutT r N ((k : ℝ≥0) * r) 0) (s₀.2.1 - s₀.1) +
        ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator 1 G *
          gap P (cutT r N ((k : ℝ≥0) * r) j)
            ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂P +
        ∑ i ∈ range n, 2 * (∫ f, prof (cutT r N ((k : ℝ≥0) * r) i) 0 f ∂P -
          ∫ f, prof (cutT r N ((k : ℝ≥0) * r) (i + 1)) 0 f ∂P - ∫ f, prof r 0 f ∂P)) := by
    calc n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P =
        ∑ k ∈ range n', ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k _ => by
          rw [hL k]; exact age_step hcP hα r A s₀ h0 c hn _
  rw [sum_add_distrib, sum_add_distrib] at hstep
  have hT0 : ∑ k ∈ range n', gap P (cutT r N ((k : ℝ≥0) * r) 0) (s₀.2.1 - s₀.1) ≤
      n' * (K₁ * (1 + d0 / (α * r))) := by
    have h := hb 0 (mem_range.2 (Nat.succ_pos n)) (s₀.2.1 - s₀.1)
    rw [div_le_iff₀ hpos] at h
    simp only [Int.cast_zero, sub_zero] at h
    rw [← hd0def, abs_of_nonneg hd0] at h
    simp only [cutT_age]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hB0 : ∑ k ∈ range n', ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator 1 G *
      gap P (cutT r N ((k : ℝ≥0) * r) j)
        ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂P ≤
      n' * (K₁ * (1 + d0 / (α * r))) := by
    rw [sum_comm]
    calc _ ≤ ∑ j ∈ range (n + 1), n' * K₁ * ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
          wt α r (pchain r A s₀ (gwin r j G) c j) ∂P :=
          sum_le_sum fun j hj => bot_avg hcP hα h1 A s₀ c hn
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) hpos (hb j hj)
      _ = n' * K₁ * (1 + d0 / (α * r)) := by rw [← mul_sum, ev_sum hcP h1 A s₀ hab c hn]
      _ = _ := by ring
  have hE0 := exc_tele r hn n' (fun t => ∫ f, prof t 0 f ∂P)
  rw [hE0] at hstep
  have hfin : n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂P ≤
      n' * (2 * K₁ * (1 + d0 / (α * r)) +
        ∑ i ∈ range n, 2 * ((∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
          ∫ f, prof (tau r N i) 0 f ∂P) / n' - ∫ f, prof r 0 f ∂P)) := by
    have e : n' * (2 * K₁ * (1 + d0 / (α * r)) +
        ∑ i ∈ range n, 2 * ((∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
          ∫ f, prof (tau r N i) 0 f ∂P) / n' - ∫ f, prof r 0 f ∂P)) =
        n' * (K₁ * (1 + d0 / (α * r))) + n' * (K₁ * (1 + d0 / (α * r))) +
        ∑ i ∈ range n, 2 * (∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
          ∫ f, prof (tau r N i) 0 f ∂P - n' * ∫ f, prof r 0 f ∂P) := by
      rw [mul_add, mul_sum]
      have e2 : ∀ i ∈ range n, (n':ℝ) * (2 * ((∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
          ∫ f, prof (tau r N i) 0 f ∂P) / n' - ∫ f, prof r 0 f ∂P)) =
          2 * (∫ f, prof (Cell.Edge.age (tau r N i) r n') 0 f ∂P -
            ∫ f, prof (tau r N i) 0 f ∂P - n' * ∫ f, prof r 0 f ∂P) := fun i _ => by
        field_simp
      rw [sum_congr rfl e2]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left hfin hpos

/-- **E:power-edge-rewards, uniformly**: E|y_n| ≤ C β (1 + x₀ + n δ_r/M_r), with C and the
first age before the fraction, for every stopping level A and every coin word. -/
theorem edge_rewards : ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      ∀ A β : ℝ, 0 ≤ β → ∀ a₀ b₀ : ℤ, a₀ ≤ b₀ → ∀ N n : ℕ, n ≤ N → ∀ c : ℕ → Bool,
        ∫ f, |ys β (Mu α K r) (pchain r A (a₀, b₀, 0) (pwins r N f) c n)| ∂P ≤
          β * (C * (1 + ((b₀ - a₀ : ℤ) : ℝ) / (α * r)) +
            2 * n * ((r:ℝ) * v0 P - ∫ f, prof r 0 f ∂P) / Mu α K r) := by
  obtain ⟨C, r₀, hC, h₀, hage⟩ := age_film
  refine ⟨2 * C, r₀, by positivity, h₀,
    fun α P _ ε K T E r hr hT A β hβ a₀ b₀ hab N n hn c => ?_⟩
  have h1 : 1 ≤ (α:ℝ) * r := h₀.trans hr
  have hM : 0 < Mu α K r := E.scale_pos (by linarith)
  have hcore := rewards_le E (hage α P ε K T E r hr hT) h1 A (a₀, b₀, 0) rfl hab c hn
  dsimp only at hcore
  have e : (fun f => |ys β (Mu α K r)
      (pchain r A (a₀, b₀, 0) (pwins r N f) c n)|) = fun f =>
      β / Mu α K r *
        |(pchain r A (a₀, b₀, 0) (pwins r N f) c n).2.2| := by
    funext f
    simp only [ys]
    rw [abs_div, abs_mul, abs_of_nonneg hβ, abs_of_pos hM]
    ring
  rw [e, integral_const_mul]
  calc _ ≤ β / Mu α K r *
        (2 * (C * Mu α K r) *
          (1 + ((b₀ - a₀ : ℤ) : ℝ) / (α * r)) +
        2 * n * ((r:ℝ) * v0 P - ∫ f, prof r 0 f ∂P)) :=
        mul_le_mul_of_nonneg_left hcore (div_nonneg hβ hM.le)
    _ = _ := by field_simp

end TetrominoDeposition.Mix.Edge
