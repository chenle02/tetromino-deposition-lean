/-
Le Chen. Two anchor centres for each connection event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (CostComparison)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ C u s a : ℝ}
  {X : AxisZ} {z i j : ℤ} {k : ℕ}

/-- Use the initial anchor as centre for the prefix and the terminal
anchor for the suffix, regardless of the distance between the two bins. -/
lemma bridge_ends (h : S.Physical v) (hf : F.Valid S v B₀)
    (hC : 1 ≤ C) (hu : 1 ≤ u) (hr : BridgeReady S F C u s k)
    (hi : CostComparison S (v 0) F (1/8) C k (a-s) (3*s) (anchor S s z i) u X)
    (hj : CostComparison S (v 0) F (1/8) C k (a-s) (3*s) (anchor S s z j) u X) :
    Bridges S (v 0) (bridgeSize F C u k) a s z i j X := by
  have hs := h.t₀_ge.trans hr.base
  constructor
  · intro l hl x hx
    obtain ⟨hl',hl''⟩ := hl.1
    refine bridge_cost h hf hC hu hr hi (.inl rfl) (.inl rfl)
      le_rfl ?_ ?_ (.inl rfl) (bridge_displacement hx)
    · change l ≤ a-s+3*s
      linarith
    · change s ≤ l-(a-s)
      linarith
  · intro l hl x hx
    obtain ⟨hl',hl''⟩ := hl.1
    refine bridge_cost h hf hC hu hr hj (.inr (.inl rfl)) (.inl rfl)
      ?_ le_rfl ?_ (.inr rfl) ?_
    · change a-s ≤ l
      linarith
    · change s ≤ a-s+3*s-l
      linarith
    · rw [abs_sub_comm]
      exact bridge_displacement hx

end TetrominoDeposition.Shells.Free
