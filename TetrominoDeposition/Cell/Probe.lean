/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ScoreChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

def spike (x : ℤ) (m : ℕ) : Profile ℕ := fun i => if i = x then m else 0

/-- A probe height at every integer scale tests one passage threshold. -/
def probe (w : Window) (x y q : ℤ) (r : Counts × Marks) :=
  ∀ m : ℕ, (m : ℤ) + q ≤ flow raise r.1 r.2 w.val.1 (spike x m) w.val.2 y

lemma probe_meas (w : Window) (x y q : ℤ) : MeasurableSet {r | probe w x y q r} := by
  obtain ⟨read,hm,he⟩ := flow_causal reads_raise w.val.1 w.val.2 y
  apply test_forall
  intro m
  have h : Measurable (fun r : Counts × Marks =>
      flow raise r.1 r.2 w.val.1 (spike x m) w.val.2 y) := by
    simp only [he]
    exact hm.comp ((measurable_stopped _).prodMk measurable_const)
  exact h (show MeasurableSet {k : ℕ | (m : ℤ) + q ≤ k} from (to_countable _).measurableSet)

lemma probe_iff (hn : good n) :
    probe w x y q (n,b) ↔ ∃ a ∈ weightsAt n b w.val.1 w.val.2 x y, q ≤ a := by
  have hpath := (path_formula hn b _ _ w.property y).2.1
  constructor
  · intro h
    let t := flow raise n b w.val.1 0 w.val.2 y
    let m := ((t : ℤ) - q).toNat + 1
    have ht : (t : ℤ) < m + q := by unfold m; omega
    obtain ⟨⟨cs,i,a⟩,hp,he⟩ := (hpath (spike x m)).1
    have hle : (m : ℤ) + q ≤ (spike x m i : ℤ) + a := (h m).trans he.ge
    have hu : (0 : ℤ) + a ≤ t := (hpath 0).2 ⟨(cs,i,a),hp,rfl⟩
    by_cases hi : i = x
    · subst i
      simp only [spike,ite_true] at hle
      exact ⟨a,⟨cs,hp⟩,by omega⟩
    · simp only [spike,ite_eq_right hi,Nat.cast_zero] at hle
      exact (ht.not_ge (hle.trans hu)).elim
  · rintro ⟨a,⟨cs,hp⟩,ha⟩ m
    have hle : (spike x m x : ℤ) + a ≤ flow raise n b w.val.1 (spike x m) w.val.2 y :=
      (hpath (spike x m)).2 ⟨(cs,x,a),hp,rfl⟩
    simp only [spike,ite_true] at hle
    exact le_trans (by omega : (m : ℤ) + q ≤ (m : ℤ) + a) hle

end TetrominoDeposition.Cell
