/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkDecay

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

lemma link_stop (ht : 1 ≤ T) (hlog : Real.log T ≤ tp T 1)
    (hθ : tp T (-4) ≤ 1/13) (hl : tp T 420 ≤ (t:ℝ)) (hs : (t:ℝ) ≤ tp T 801) :
    ∃ j : ℕ, (j:ℝ) ≤ 2*tp T 5 ∧
      tp T 420/2 ≤ (linkTime (tp T (-4)) t j:ℝ) ∧
      (linkTime (tp T (-4)) t j:ℝ) ≤ tp T 420 ∧
      ∀ i < j, tp T 420 ≤ (linkTime (tp T (-4)) t i:ℝ) := by
  let L := linkTime (tp T (-4)) t
  have he : ∃ i : ℕ, (L i:ℝ) ≤ tp T 420 := ⟨_,link_decay ht hlog hθ hs⟩
  let j := Nat.find he
  have hpre (i : ℕ) (hi : i < j) : tp T 420 ≤ (L i:ℝ) :=
    le_of_not_ge (Nat.find_min he hi)
  refine ⟨j,?_,?_,Nat.find_spec he,hpre⟩
  · have hi : j ≤ ⌈tp T 5⌉₊ := Nat.find_min' he (link_decay ht hlog hθ hs)
    have hj : (j:ℝ) ≤ (⌈tp T 5⌉₊:ℝ) := by exact_mod_cast hi
    linarith only [hj,Nat.ceil_lt_add_one (tp_pos ht 5).le,one_le_tp ht (by norm_num : (0:ℝ) ≤ 5)]
  cases hj : j with
  | zero =>
    rw [link_time_start]
    linarith only [hl,tp_pos ht 420]
  | succ i =>
    have hi := hpre i (by omega)
    rw [link_time_step hθ]
    exact (show tp T 420/2 = 1/2*tp T 420 by ring).trans_le
      (mul_le_mul (by linarith) hi (tp_pos ht 420).le (by linarith))

end Chord

end TetrominoDeposition.Cell
