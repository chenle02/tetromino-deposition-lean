/-
Le Chen. Sitewise recovery in the original law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryCover

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

/-- The first factor counts the choices and the second pays for the
recovery windows and the additive error in the recovered count. -/
def fee (A x : ℝ) (j : ℕ) : ℝ :=
  let d := (budget A x : ℝ)
  d * ((2*d+1) * (1+d)^j) * A

private lemma fee_sum (A x b : ℝ) (ha : 1 ≤ A) (j : ℕ)
    (f : ℤ → ℝ≥0∞) (v : ℝ≥0∞)
    (h : ∑' i, f i ≤
      ((2*(budget A x:ℝ≥0∞)+1) * (1+budget A x)^j) * v) :
    (∑' i, (budget A x:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp b) * f i)) ≤
      ENNReal.ofReal (fee A x j * Real.exp b) * v := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (mul_le_mul_right h _) _).trans_eq ?_
  unfold fee
  dsimp only
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ A)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t s : Time}

/-- Use the universal gate. The two sums count choices only after the
right-hand sides have returned to a common field. -/
lemma accounting (hc : MarkedClocks α μ N M) (hst : s ≤ t)
    {y : ℤ} {j : ℕ} {h P lam₀ ω A B D c : ℝ} (ha : 1 ≤ A)
    (hr : SiteRecovery μ N M t s y j h P lam₀ ω A B D c) :
    moment μ N M t s y (j+1) h ≤
      ENNReal.ofReal (fee A h j * Real.exp (A * h^(1-lam₀))) *
        (1 + moment μ N M t s y j (B*h)) +
      ∑' l : ℕ, (if h ≤ D * 2^l then
        ENNReal.ofReal (fee A (2^l) j * Real.exp (-c * ((2:ℝ)^l)^(1-ω))) *
          moment μ N M t s y (j+1) (D * 2^l) else 0) := by
  let U := fun x w => sites (N w) (marks (M w)) t s y x
  let Z := fun x w => count (N w) (marks (M w)) t s y x
  let d := budget A h
  let u := fun l : ℕ => (2:ℝ)^l
  let m := fun l => budget A (u l)
  obtain ⟨W, _, _, per⟩ := hr
  let g := fun i => charge μ {w | |i - W w| ≤ (d:ℤ)} (Z (B*h)) d j
  let f := fun l i =>
    charge μ {w | ∃ k ∈ U (D * u l) w, |i - k| ≤ (m l:ℤ)} (Z (D * u l)) (m l) j
  let goodTerm := fun i => (d:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp (A * h^(1-lam₀))) * g i)
  let badTerm := fun l i => if h ≤ D * u l then
    (m l:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp (-c * (u l)^(1-ω))) * f l i) else 0
  have hz := count_aemeasurable hc hst y h
  have hsite : ∀ i, NullMeasurableSet {w | i ∈ U h w} μ ∧
      charge μ {w | i ∈ U h w} (Z h) 0 j ≤ goodTerm i + ∑' l, badTerm l i := by
    intro i
    obtain ⟨S, F, hs, hf, hcov, hg⟩ := per i
    have he := hg univ MeasurableSet.univ
    simp only [preimage_univ, univ_inter] at he
    exact cover_sum (p := fun l => h ≤ D * u l) (V := fun l =>
      ENNReal.ofReal (A * Real.exp (-c * (u l)^(1-ω))) * f l i) hz hs hf hcov he.1 he.2
  rw [moment, moment_sum (U h) j hz (fun i => (hsite i).1) (sites_ae_finite hc hst y h)
    (fun _ => rfl)]
  refine (tsum_le_tsum (fun i => (hsite i).2)).trans ?_
  rw [tsum_add, tsum_comm (f := fun i l => badTerm l i)]
  refine add_le_add (fee_sum A h _ ha j g _ (winner_sum W (Z (B*h)) d j)) ?_
  refine tsum_le_tsum fun l => ?_
  by_cases hl : h ≤ D * u l
  · simp only [badTerm, u, show h ≤ D * 2^l from hl, ite_true]
    exact fee_sum A (u l) _ ha j (f l) _
      (window_sum (U (D * u l)) (Z (D * u l)) (m l) j
        (sites_ae_finite hc hst y _) (fun _ => rfl))
  · simp [badTerm, hl]

end FixedCount

end TetrominoDeposition.Cell
