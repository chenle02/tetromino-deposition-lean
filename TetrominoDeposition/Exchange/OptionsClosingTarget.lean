/-
Le Chen. The closure M10, first half. Off one rare event of the given clocks, at every
cut in the bulk two paths fail at no more than a fraction ε of the dyadic radii. Book, Chapter
16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsChainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Count
open Shells.Variables

open scoped Classical in
/-- One application of the argument, for the separation w. The tolerance ξ comes after ε and w.
The meetings use any w, and the separation uses the given one. The cut (t₁,x) is in the
coordinates of the slab [0,H]; the system Y may depend on it. The slack h is at most the unit of
the smallest radius. The range n^4 of the sites x is that of `bulk`. -/
def ClosingSupply.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let g := Cell.stored N B
    let Q := P.map g
    ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v →
      (∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
        ∀ d e p : ℝ, 0 < d → d < e → e < p →
          Conclusion ρ (Cell.stored frames flags) S (v 0) d e p) →
      Interior.Inside (Q.prod Q) S →
      Count.Estimate.{u} (P.prod P) (Prod.map g g) (Q.prod Q) S (v 0) →
      ∀ δ e D₀ ε w : ℝ, 0 < δ → δ < e → 1 ≤ D₀ → 0 < ε → 0 < w → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
        ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (H h : ℝ) (l : Ordered.Offers),
          0 ≤ H → H ≤ (n:ℝ)^(2:ℝ) → 0 ≤ h → h ≤ S.B ((n:ℝ)^δ) →
          (∀ k, |(l.site k:ℝ)| ≤ (n:ℝ)^(2:ℝ)) → |(l.j:ℝ)| ≤ (n:ℝ)^(2:ℝ) →
          (∀ᵐ z ∂P.prod P, Reached H (Prod.map g g z) (rewards l)) →
          (∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
            ∀ᵐ z ∂ρ.prod ρ, Reached H (axis z) (rewards l)) →
          ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ENNReal.ofReal (K * (n:ℝ)^(-κ)) ∧
            ∀ ω ∉ E, ∀ (t₁ : ℝ) (x : ℤ), 60*(n:ℝ)^e+1 ≤ t₁ → t₁+60*(n:ℝ)^e+1 ≤ H →
              |(x:ℝ)| ≤ (n:ℝ)^(4:ℝ) →
              ∃ Y : AxisZ, Shifted (N ω) (B ω) H.toNNReal Y ∧ RegularAxis Y ∧
                ∀ p : Bool → History, Witnesses l H h t₁ x Y p →
                  (((indices δ e n).filter fun j =>
                    FailsAt l H (radius j) (S.W (radius j)) (S.B (radius j)) D₀ ξ w t₁ x Y).card
                      : ℝ) ≤ ε * ((indices δ e n).card : ℝ)

end TetrominoDeposition.Exchange
