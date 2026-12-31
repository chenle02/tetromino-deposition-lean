/-
Le Chen. The length of a word with fixed outside launches. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ProgramLaw

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.SplitMean

open Graphical

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
private lemma fill_prefix (A : Set (ZMod M)) (n : ℕ) (p : Program M)
    (z : ℕ → Slot M) {b : ℕ}
    (hb : ∀ z, (fill A p z).length ≤ b) :
    (fill A (List.replicate n none ++ p) z).length ≤ 2 * n + b := by
  induction n generalizing z with
  | zero => simpa using hb z
  | succ n ih =>
    have he : (emit A (z 0)).length ≤ 2 := by
      unfold emit
      split_ifs <;> simp
    rw [List.replicate_succ, List.cons_append, fill, List.length_append]
    have hi := ih (fun k => z (k+1))
    omega

omit [NeZero M] in
private lemma length_le (A : Set (ZMod M)) (K : Time → ℕ) (hK : Monotone K)
    (T : Time) (D : List (Background M)) (ho : D.Pairwise (fun d e => d.1 < e.1))
    (ht : ∀ d ∈ D, d.1 ≤ T) (j : ℕ) (hj : ∀ d ∈ D, j ≤ K d.1)
    (z : ℕ → Slot M) :
    (fill A (program K T j D) z).length ≤ 2 * (K T - j + D.length) := by
  induction D generalizing j z with
  | nil =>
    simpa [program] using
      (fill_prefix A (K T - j) [] z (b := 0) (fun _ => by simp [fill]))
  | cons d D ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp ho
    have hi := ih h₂ (fun e h => ht e (List.mem_cons_of_mem _ h))
      (K d.1) (fun e h => hK (h₁ e h).le)
    have hf : (fixedGroup d).length ≤ 2 := by
      unfold fixedGroup
      split <;> simp
    have hl := hK (ht d List.mem_cons_self)
    have hr := hj d List.mem_cons_self
    rw [program, List.length_cons]
    refine (fill_prefix A (K d.1 - j) _ z
      (b := 2 + 2 * (K T - K d.1 + D.length)) ?_).trans (by omega)
    intro y
    rw [fill, List.length_append]
    exact Nat.add_le_add hf (hi y)

/-- Each proposal or fixed launch contributes at most two letters. -/
lemma paired_length {A : Set (ZMod M)} {T : Time} {D : List (Background M)}
    (hd : fixedOutside A T D) {n : Counts} (hn : regular n)
    (b : Cell.Bits) (u : JarRows M) :
    (pairedWord A T D n b u).length ≤ 2 * (total (sites M n) T + D.length) := by
  simpa only [Nat.sub_zero, pairedWord] using length_le A _ (total_mono M hn) T D hd.2.1
    (fun d h => (hd.2.2 d h).1) 0 (fun _ _ => Nat.zero_le _) (choices n b u)

end TetrominoDeposition.Ring.SplitMean
