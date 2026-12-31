module

public import TetrominoDeposition.Cell.Field
public import TetrominoDeposition.Cell.Products

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def later (a : Time) (t : ℕ → Time) (n : ℕ) := a + t n

lemma later_mono {t : ℕ → Time} (ht : Monotone t) (a : Time) : Monotone (later a t) :=
  fun _ _ hij => add_le_add_right (ht hij) _

/-- Shifting the entire observation schedule preserves the law of its
increments. The first time of either schedule can be positive. -/
lemma shifted_increments (h : MarkedClocks α P N B) (p : Tag) (a : Time)
    {t : ℕ → Time} (ht : Monotone t) :
    IdentDistrib (fun ω => increments (later a t) (clocksOf N B ω p))
      (fun ω => increments t (clocksOf N B ω p)) P P := by
  have hs := stream_steps h p.1 p.2
  have hm := channel_meas h p.1 p.2
  refine independent_family (hs.nat (later_mono ht a)) (hs.nat ht)
    (fun _ => hm.eval.sub hm.eval) (fun _ => hm.eval.sub hm.eval) ?_
  intro k
  refine (stream_law h p.1 p.2 (later_mono ht a (Nat.le_succ k))).map_eq.trans ?_
  simp only [later,add_tsub_add_eq_tsub_left]
  exact (stream_law h p.1 p.2 (ht (Nat.le_succ k))).map_eq.symm

lemma read_later {x : Time → ℕ} (hx : Monotone x) (a : Time)
    {t : ℕ → Time} (h₀ : t 0 = 0) (ht : Monotone t) (k : ℕ) :
    reconstruct (increments (later a t) x) k = x (a + t k) - x a := by
  induction k with
  | zero => simp [reconstruct,h₀]
  | succ k ih =>
    unfold reconstruct at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have h₁ : x a ≤ x (a + t k) := hx le_self_add
    have h₂ : x (a + t k) ≤ x (a + t (k+1)) := hx (later_mono ht a (Nat.le_succ k))
    unfold increments later
    omega

end TetrominoDeposition.Cell
