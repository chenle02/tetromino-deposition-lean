/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Chain.lean and Union.lean for the
square word length.
-/
module

public import TetrominoDeposition.Ring.Join.Based

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding join_cost chain_route linkOK

/-- Two routes over consecutive intervals glue, and their costs add. -/
lemma join_cost {n : Counts} {b : Marks} {v : ℝ} {s r t : Time} {x y z : ℤ} {K₁ K₂ : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t)
    (later : ∃ cs d, Route n b r y (Ioc r t) cs z d ∧ v * ((t : ℝ) - r) - (cs.length : ℝ) ≤ K₁)
    (earlier : ∃ cs e, Route n b s z (Ioc s r) cs x e ∧ v * ((r : ℝ) - s) - (cs.length : ℝ) ≤ K₂) :
    ∃ cs q, Route n b s y (Ioc s t) cs x q ∧ v * ((t : ℝ) - s) - (cs.length : ℝ) ≤ K₁ + K₂ := by
  obtain ⟨l, d, hl, hd⟩ := later
  obtain ⟨e, a, he, ha⟩ := earlier
  refine ⟨l ++ e, a + d, join_route hsr hrt hl he, ?_⟩
  rw [List.length_append]
  push_cast
  linarith

/-- A chain of L links with increasing times τ 0 ≤ … ≤ τ L, the link i a route over
(τ i, τ (i+1)] from z (i+1) to z i of cost ≤ K i, glues to one route over (τ 0, τ L]
from z L to z 0 of cost ≤ Σ_{i<L} K i. -/
lemma chain_route {n : Counts} {b : Marks} {v : ℝ} (τ : ℕ → Time) (z : ℕ → ℤ) (K : ℕ → ℝ) :
    ∀ L : ℕ, (∀ i < L, τ i ≤ τ (i + 1)) →
      (∀ i < L, ∃ cs q, Route n b (τ i) (z (i + 1)) (Ioc (τ i) (τ (i + 1))) cs (z i) q ∧
        v * ((τ (i + 1) : ℝ) - τ i) - (cs.length : ℝ) ≤ K i) →
      τ 0 ≤ τ L ∧ ∃ cs q, Route n b (τ 0) (z L) (Ioc (τ 0) (τ L)) cs (z 0) q ∧
        v * ((τ L : ℝ) - τ 0) - (cs.length : ℝ) ≤ ∑ i ∈ Finset.range L, K i := by
  intro L
  induction L with
  | zero =>
    intro _ _
    refine ⟨le_rfl, [], 0, Route.stop fun u hu => absurd (hu.1.trans_le hu.2) (lt_irrefl _), ?_⟩
    simp
  | succ L ih =>
    intro hτ hl
    obtain ⟨h0, ih'⟩ := ih (fun i hi => hτ i (by omega)) (fun i hi => hl i (by omega))
    have hL := hτ L (by omega)
    refine ⟨h0.trans hL, ?_⟩
    obtain ⟨cs, q, hr, hq⟩ := join_cost h0 hL (hl L (by omega)) ih'
    exact ⟨cs, q, hr, by rw [Finset.sum_range_succ]; linarith⟩

def linkOK (n : Counts) (b : Marks) (v K k u' : ℝ) (B : ℝ → ℝ) (τ : Time × Time × ℤ × ℤ) :
    Prop :=
  ∃ cs r, Route n b τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs τ.2.2.2 r ∧
    v * ((τ.2.1 : ℝ) - τ.1) - (cs.length : ℝ) ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k

end TetrominoDeposition.Sh.Crossing.Slab.III1
