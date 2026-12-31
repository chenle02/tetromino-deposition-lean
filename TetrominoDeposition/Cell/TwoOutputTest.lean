/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ExtendedScore
public import TetrominoDeposition.Cell.FutureSiteBound
public import TetrominoDeposition.Cell.TwoSites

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

def terminalHigh (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ)
    (t s : Time) (w e : ℝ) (y : ℤ) :=
  {ω | (s:ℝ)*v w+e < lineScore (N ω) (marks (M ω)) y (spanWindow t s) .output w}

lemma two_output_test (hc : MarkedClocks α P N M)
    (G : ℤ → Prop) (F : ℤ → ℤ) (y : ℤ) (hD : 0 ≤ D)
    (hF : ∀ z, G z → (F z = y ∨ F z = y+1) ∧ tiltLoss v a s ((z:ℝ)-F z) w ≤ e)
    (hlink : ∀ z i : ℤ, tiltLoss v a s ((z:ℝ)-i) w ≤ e →
      P.real (joinFailure N M (t+s) s z i (bestValue v a s ((z:ℝ)-i)-54*e)) ≤ D)
    (hscore : ∀ i, P.real (terminalHigh N M v t (s+s) w e i) ≤ C) :
    P.real (highOutputs N M t s w G ((s:ℝ)*v w+56*e)) ≤ D+2*C := by
  obtain ⟨J,hi,hm,hj⟩ := choose_high_site hc t s w G ((s:ℝ)*v w+56*e)
  let U := fun z : ℤ => bestValue v a s ((z:ℝ)-F z)-54*e
  have hf := future_site_bound hc hi hm G F U hD (fun z h => hlink z _ (hF z h).2)
  let A := terminalHigh N M v t (s+s) w e
  have h₂ : P.real (A y ∪ A (y+1)) ≤ 2*C :=
    (measureReal_union_le _ _).trans (by rw [two_mul]; exact add_le_add (hscore _) (hscore _))
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add hf h₂))
  filter_upwards [search_event hc.1,hj] with ω hn hw hh
  obtain ⟨hg,hh'⟩ := hw hh
  by_cases h : ω ∈ joinFailure N M (t+s) s (J ω) (F (J ω)) (U (J ω))
  · exact .inl ⟨hg,h⟩
  have he : ω ∈ A (F (J ω)) :=
    extended_high hn.1 hn.2 hh' (hF _ hg).2 (not_not.mp h)
  rcases (hF _ hg).1 with h₁|h₁
  · rw [h₁] at he
    exact .inr (.inl he)
  rw [h₁] at he
  exact .inr (.inr he)

end Chord

end TetrominoDeposition.Cell
