/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.HighSiteChoice
public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma extension_score (hn : good n) (hd : exactDepth n) (m : Marks) (t s : Time)
    (x y : ℤ) (w : ℝ) {k : ℤ}
    (hk : k ∈ weightsAt n m (t+s) (t+s+s) x y) :
    lineScore n m x (spanWindow t s) .output w + ((k:ℝ)+w*((x:ℝ)-y)) ≤
      lineScore n m y (spanWindow t (s+s)) .output w := by
  have h₀ := winning_leg hn hd m (spanWindow t s) x .output w
  have h₁ : leg n m (t+s) (t+s+s) x y w ((k:ℝ)+w*((x:ℝ)-y)) :=
    ⟨k,best_weight hn le_self_add hk,rfl⟩
  have h₂ := leg.join hn (le_self_add : t ≤ t+s) le_self_add h₀ h₁
  rw [add_assoc] at h₂
  exact h₂.to_output (v:=spanWindow t (s+s)) hn hd

lemma extended_high {m : Bits} (hn : good n) (hd : exactDepth n)
    (hp : (s:ℝ)*v w + 56*e < lineScore n (marks m) x (spanWindow t s) .output w)
    (hl : tiltLoss v a s ((x:ℝ)-y) w ≤ e)
    (hs : ∃ k ∈ weightsAt n (marks m) (t+s) (t+s+s) x y,
      bestValue v a s ((x:ℝ)-y) - 54*e ≤ (k:ℝ)) :
    ((s+s:Time):ℝ)*v w+e < lineScore n (marks m) y (spanWindow t (s+s)) .output w := by
  obtain ⟨k,hk,hk'⟩ := hs
  refine lt_of_lt_of_le ?_ (extension_score hn hd _ _ _ _ _ _ hk)
  rw [NNReal.coe_add]
  unfold tiltLoss objective at hl
  linarith only [hp,hl,hk']

end Chord

end TetrominoDeposition.Cell
