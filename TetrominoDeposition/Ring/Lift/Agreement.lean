/-
Le Chen. Convergence of the coupled search for every good clock realization. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Period

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {n : Counts} {L : ℕ} [NeZero L]

lemma eventually_record (L : ℕ) [NeZero L] (hn : good n) (b : Cell.Bits)
    (T : Time) (I : List ℤ) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ I, ∀ q V,
      record (word (2^j*L) (counters (2^j*L) n) (bits (2^j*L) b) T) x q V ↔
        lineRecord n b (Ioc 0 T) x q V := by
  induction I with
  | nil => simp
  | cons x I ih =>
    obtain ⟨k,hk⟩ := hn.2 0 T bot_le x
    filter_upwards [ih,eventually_ge_atTop (2*(x.natAbs+4*(k+1)))] with j hj hb
    intro y hy q V
    rcases List.mem_cons.mp hy with rfl|h
    · have hm : j < 2^j*L := Nat.lt_two_pow_self.trans_le
        (Nat.le_mul_of_pos_right _ (NeZero.pos L))
      exact local_search hn.1 (counters_regular hn.1 _)
        (period_near n b _ _ _ (hb.trans_lt hm)) hk q V
    · exact hj y h q V

lemma eventually_event (L : ℕ) [NeZero L] (hn : good n) (b : Cell.Bits)
    (T : Time) (v : Visit) (a : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      onRing (2^j*L) T v a (counters (2^j*L) n) (bits (2^j*L) b) ↔ onLine T v a n b := by
  rcases v with ⟨I,c,d⟩
  filter_upwards [eventually_record L hn b T I] with j hj
  rw [onRing,wins_record,line_iff]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  simp only [hj x hx]

end TetrominoDeposition.Ring.Lift
