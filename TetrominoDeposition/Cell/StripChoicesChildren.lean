/-
Le Chen. Reindex the changes on the finer partition. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesTerminal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma children {α : unitInterval} {ρ : Measure Film}
    {T s l : Time} {u : ℝ} {b : Bool} {m z q A R π D : ℝ} {S W : Time → ℝ}
    (hw : Witness α ρ T u b m z q A R π D S W)
    {j n : ℕ} (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (hr : (T:ℝ)/R ≤ (l:ℝ)) :
    ∀ i < j, ∀ k < n,
      childChanges ρ α T ((i:Time)*s+(k:Time)*l) l u b m z q (A^2*S l) R π D (S T) := by
  intro i hi k hk
  have hh := Nat.mul_le_mul_right n (show i+1 ≤ j from hi)
  rw [Nat.add_mul,one_mul] at hh
  have hk' := (Nat.add_lt_add_left hk (i*n)).trans_le hh
  have he : ((j*n:ℕ):Time)*l = T := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  have hd := hw.change l hr (i*n+k) (j*n) hk' he
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,hs] at hd
  exact hd

end StripChoices

end TetrominoDeposition.Cell
