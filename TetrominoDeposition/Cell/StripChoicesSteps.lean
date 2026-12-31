/-
Le Chen. The N refinements and the last partition. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesApply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma steps {H : ℕ} {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T : Time} {v : ℝ → ℝ} {a u : ℝ} {b : Bool} {m z π D C₀ C : ℝ} {S W : Time → ℝ}
    (hc : MarkedClocks α ρ frames flags)
    (hH : 2040000 ≤ (H:ℝ)) (hD : 1 ≤ D) (hπ : 0 < π)
    (hu : DivisionAt D C₀ C H)
    (hy : RampScales T (periodRatio H) S)
    (hr : Ranges ρ T v a u C₀ (base H) (periodRatio H) π S W)
    (hw : Witness α ρ T u b m z (momentOrder H) (base H) (periodRatio H) π D S W)
    (hW : ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) →
      0 < W l ∧ 0 ≤ W T ∧ (periodRatio H)^4*W T < (periodRatio H)^10*(⌈W l⌉₊:ℝ)) :
    let G := rampTail b m z (momentOrder H) ∘ recordScore T u
    let N := 100*H
    let E := fun d => pieceEnergy ρ tape G (length H T d) (count H d)
    variance (G ∘ tape) ρ ≤ E 0 ∧ E N ≤ 4*D*(base H)^4*π*(S T)^2 ∧
    ∀ d < N,
      let J := childEnergy ρ tape G (length H T d) (length H T (d+1)) (count H d) (arity H)
      2*E d ≤ E (d+1)+J ∧ J ≤ C*(base H)^(-(10:ℝ))*π*(S T)^2 := by
  intro G N E
  have h (d : ℕ) (hd : d ≤ N) :=
    energy hc hw hD hπ hy (count_pos H d) (horizon H d T) (length_range hd T).1
      (length_range hd T).2
  refine ⟨(h 0 (Nat.zero_le _)).1,(h N le_rfl).2.1,?_⟩
  intro d hd J
  refine ⟨?_,apply_division hc hH hπ hu hy hr hw hW d hd⟩
  have he := (h d hd.le).2.2 _ _ (arity_pos H) (refine_length H d T)
  rw [← grid] at he
  exact he

end StripChoices

end TetrominoDeposition.Cell
