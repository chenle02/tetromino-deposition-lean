/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/OnePair.lean for the square word
length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Target
public import TetrominoDeposition.Ring.Join.Based

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding Directions Selector directions_selector selector_moments
universe w

/-- A family of Directions selectors with constants c, C, t₁: for every duration
t ≥ t₁ the selector F t has all clauses of `Directions` at t, the route clause
included (the body of `Directions` after its ∃ F). -/
def Selector.{w'} (α : unitInterval) (v : ℝ) (B : ℝ → ℝ) (c C t₁ : ℝ)
    (F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ) : Prop :=
  ∀ t : Time, t₁ ≤ (t : ℝ) →
    (∀ τ, Measurable (F t τ)) ∧
    (∀ τ x x' θ, Cell.atCut t x = Cell.atCut t x' → F t τ (x, θ) = F t τ (x', θ)) ∧
    ∀ (Ω : Type w') [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits) (U : Ω → ℝ),
      MarkedClocks α P N M → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) P →
      IndepFun (fun ω => (N ω, M ω)) U P →
      let Z := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).1
      let Q := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).2
      (∀ᵐ ω ∂P, ∀ τ, (Q τ ω : ℝ) ∈ valuesAt 1 (N ω) (M ω) 0 t (Z τ ω) 0) ∧
      ∀ τ : Bool, Integrable (fun ω => (Z τ ω : ℝ)) P ∧
        c * B t ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z τ ω : ℝ) ∂P ∧
        let E := fun ω => Real.exp (c * (|(Z τ ω : ℝ)| / B t ^ 2 +
          max 0 ((t : ℝ) * v - Q τ ω) / B t))
        Integrable E P ∧ ∫ ω, E ω ∂P ≤ C

/-- `Directions` gives a selector family: one choice of F for every duration t ≥ t₁. -/
lemma directions_selector {v : ℝ} {B : ℝ → ℝ} (hd : Directions.{w} v B) :
    ∃ c C t₁ : ℝ, ∃ F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ,
      0 < c ∧ 0 < C ∧ Selector.{w} 1 v B c C t₁ F := by
  obtain ⟨c, C, t₁, hc, hC, hall⟩ := hd
  choose! F hF using hall
  exact ⟨c, C, t₁, F, hc, hC, hF⟩

/-- The moments of a selector at a duration l ≥ t₁ on Ω × coins (as in
`follow_directions`): the displacement in units B(l)² and the cost at rate c/B(l). -/
lemma selector_moments {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ} {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ}
    (hS : Selector.{w} α v B c C t₁ F) {l : Time} (hl : t₁ ≤ (l : ℝ)) (hB : 0 < B l)
    (hc : 0 ≤ c) (k : ℕ) (τ : Bool) :
    (Integrable (fun q : Ω × (ℕ → ℝ) => ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)) (P.prod coins) ∧
      c * B l ^ 2 ≤ (if τ then (1:ℝ) else -1) * ∫ q, ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ) ∂(P.prod coins) ∧
      Integrable (fun q : Ω × (ℕ → ℝ) => exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2))) (P.prod coins) ∧
      ∫ q, exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2)) ∂(P.prod coins) ≤ C) ∧
    (Integrable (fun q : Ω × (ℕ → ℝ) => exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ))))
        (P.prod coins) ∧
      ∫ q, exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ)))
        ∂(P.prod coins) ≤ C) := by
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hW : 0 < B l ^ 2 := by positivity
  have mo : Measurable fun q : Ω × (ℕ → ℝ) =>
      F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k) :=
    (hFm τ).comp ((Ring.Join.record_meas hM).prodMk (hUm k))
  have dk := hsp (Ω × (ℕ → ℝ)) (P.prod coins) (fun q => N q.1) (fun q => M q.1)
    (fun q => q.2 k) hM (hUl k) (hXU.comp measurable_id (measurable_pi_apply k))
  have mom := dir_moments (P := P.prod coins) (W := B l ^ 2) (Bt := B l)
    (L := (l : ℝ) * v) hW hB hc
    ((measurable_of_countable fun o : ℤ × ℤ => (o.1 : ℝ)).comp mo).aestronglyMeasurable
    ((measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp mo).aestronglyMeasurable
    (dk.2 τ).2.2.1 (dk.2 τ).2.2.2
  exact ⟨⟨(dk.2 τ).1, (dk.2 τ).2.1, mom.1⟩, mom.2⟩

end TetrominoDeposition.Sh.Crossing.Slab.III1
