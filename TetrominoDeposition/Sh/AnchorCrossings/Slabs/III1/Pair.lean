/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Routes.lean and Ends.lean for the
square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Routes
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Last

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding Selector one_pair_last walk_routes_ae pair_route pair_route_cost
universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- J2 steps 4–6 for one pair: one route over (s, top] from the output x at top to the
input y at s. Except with (P × coins)-probability ≤ (Cst + 16) e^{−u} there is a route of
the clocks with v t − word length ≤ K₂ B(t) u^{1/(2a)} + v h_J (h_J < 2 m_J ts): the walk's
steps carry routes of word length ≥ Q (`walk_routes_ae`, Selector route clause), glued with
the last stage's route of word length ≥ 0 (`one_pair_last`) by `join_route`. -/
lemma pair_route (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        ∃ J : ℕ, stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
          (P.prod coins) {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) s x (Ioc s top) cs y r ∧
              v * t - (cs.length : ℝ) ≤ K₂ * B t * u ^ (2 * a)⁻¹ + v * stageLen t J} ≤
            ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hone⟩ := one_pair_last hα h hR hc hC hS hD
  refine ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  have hk0 : (0 : ℝ) ≤ (2 * a)⁻¹ := inv_nonneg.mpr (by linarith [hR.2.1])
  have hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j := stageCount_pos hC₁ hk0 hu
  have htt : 0 ≤ t := le_trans (by positivity) ht
  obtain ⟨J, hJw, hJ3, -, hP⟩ := hone u t top s x y hm hu ht htop hs hxy
  refine ⟨J, hJ3, ?_⟩
  set l : ℕ → Time := fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)
  set ls : ℕ → Time := fun k => l (stageOf hm k)
  set K := cumul (stageCount C₁ (2 * a)⁻¹ u) J
  have hstep : ∀ j, 0 ≤ stepLen t C₁ (2 * a)⁻¹ u j := fun j => by
    unfold stepLen stageLen; positivity
  have hJ0 : 0 ≤ stageLen t J := by unfold stageLen; positivity
  have hsum : ∑ i ∈ Finset.range K, ((ls i : Time) : ℝ) = t - stageLen t J := by
    simp only [ls, l, Real.coe_toNNReal _ (hstep _)]
    rw [sum_stages hm (fun j => stepLen t C₁ (2 * a)⁻¹ u j) J, ← stages_used t J]
    exact Finset.sum_congr rfl fun j _ => stage_fill hC₁ hk0 hu t j
  have hfit : ∑ i ∈ Finset.range K, ls i ≤ top := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, hsum]; linarith
  have hls : ∀ k < K, t₁ ≤ ((ls k : Time) : ℝ) := fun k hk => by
    simp only [ls, l, Real.coe_toNNReal _ (hstep _)]
    exact (le_max_right _ _).trans (hJw _ (stageOf_lt hm hk))
  have hFs : ∀ k < K, guardSel F t₁ (l (stageOf hm k)) = F (ls k) := fun k hk => by
    simp only [guardSel, ls, hls k hk, ↓reduceIte]
  have hend : stepEnd top ls K = s + Real.toNNReal (stageLen t J) := by
    rw [← NNReal.coe_inj, stepEnd, NNReal.coe_sub hfit, NNReal.coe_sum, hsum, NNReal.coe_add,
      Real.coe_toNNReal _ hJ0]
    linarith
  have hroutes := walk_routes_ae (y := fun _ => (y : ℝ)) (x₀ := x)
    (Ls := fun k => ((ls k : Time) : ℝ) * v) h hS K hfit hFs hls
  refine le_trans (measure_mono_ae ?_) hP
  filter_upwards [hroutes] with q hq hbad
  intro hgood
  apply hbad
  obtain ⟨⟨-, hcost⟩, cs2, r2, hR2, _⟩ := hgood
  obtain ⟨cs1, r1, hR1, hr1⟩ := hq
  rw [hend] at hR1
  have hle1 : s ≤ s + Real.toNNReal (stageLen t J) := le_self_add
  have hle2 : s + Real.toNNReal (stageLen t J) ≤ top := by
    rw [← hend]; exact tsub_le_self
  refine ⟨cs1 ++ cs2, r2 + r1, join_route hle1 hle2 hR1 hR2, ?_⟩
  have hLs : ∑ i ∈ Finset.range K, ((ls i : Time) : ℝ) * v = v * (t - stageLen t J) := by
    rw [← Finset.sum_mul, hsum, mul_comm]
  have hc' : (walkG (fun k => guardSel F t₁ (l (stageOf hm k))) (fun _ => (y : ℝ)) x
      (fun k => ((ls k : Time) : ℝ) * v) (cut top ls) K
      (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤
      K₂ * B t * u ^ (2 * a)⁻¹ := hcost
  rw [hLs] at hr1
  rw [List.length_append]
  push_cast
  have := Nat.cast_nonneg (α := ℝ) cs2.length
  linarith

/-- J2 steps 4–7 for one pair, on P, in route form at cost K B(t) u^{1/(2a)}: the links of
the chain for L:tt-join. `pair_route` with `cost_absorb`, moved to P by `clock_event`. -/
lemma pair_route_cost (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          P {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧
              v * t - (cs.length : ℝ) ≤ K * B t * u ^ (2 * a)⁻¹} ≤ ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hpair⟩ := pair_route hα h hR hc hC hS hD
  obtain ⟨A, hA, habs⟩ := cost_absorb hR hC₁ hts
  have ht₀ : 1 ≤ t₀ := hR.1
  refine ⟨K₂ + max v 0 * A, Cst + 16, max ts t₀, by positivity, by linarith,
    lt_max_of_lt_left hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  have hts' : u * ts ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) ht
  have ht₀t : t₀ ≤ t := by
    have : max ts t₀ ≤ u * max ts t₀ := le_mul_of_one_le_left (by positivity) hu
    linarith [le_max_right ts t₀]
  obtain ⟨J, hJ3, hP⟩ := hpair u t top s x y hu hts' htop hs hxy
  refine (clock_event P _).symm.le.trans (le_trans (measure_mono ?_) hP)
  intro q hq hr
  apply hq
  obtain ⟨cs, r, hRt, hK⟩ := hr
  refine ⟨cs, r, hRt, hK.trans ?_⟩
  have hl0 : 0 ≤ stageLen t J := by
    unfold stageLen; exact div_nonneg (by linarith) (by positivity)
  have h1 := habs u t J hu ht₀t hJ3
  have h2 : v * stageLen t J ≤ max v 0 * stageLen t J :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hl0
  have h3 : max v 0 * stageLen t J ≤ max v 0 * (A * B t * u ^ (2 * a)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  nlinarith [h2, h3]

end TetrominoDeposition.Sh.Crossing.Slab.III1
