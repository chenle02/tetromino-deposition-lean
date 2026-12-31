/-
Le Chen. First visit to a boundary for unit steps. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalPrefix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma steps_small (h : Route n (marks b) s y w cs x q) :
    ∀ j ∈ cs, -1 ≤ j ∧ j ≤ (1 : ℤ) := by
  induction h with
  | stop => simp
  | step _ hf _ _ hr _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact unit_step hf hr
    · exact ih j hj

lemma first_hit (k : ℕ) (l : List ℤ) (hs : ∀ j ∈ l, -1 ≤ j ∧ j ≤ (1 : ℤ))
    (u : ℤ) (hu : |u| ≤ (k : ℤ)) (h : (k : ℤ) < |u + l.sum|) :
    ∃ a d : List ℤ, l = a ++ d ∧ (u + a.sum = k ∨ u + a.sum = -(k:ℤ)) := by
  induction l generalizing u with
  | nil => simp at h; omega
  | cons j l ih =>
    by_cases he : |u| = (k : ℤ)
    · refine ⟨[],j::l,rfl,?_⟩
      simp only [List.sum_nil, add_zero]
      rw [abs_eq (by positivity)] at he
      exact he
    have hj := hs j (List.mem_cons_self ..)
    rw [List.sum_cons, ← add_assoc] at h
    obtain ⟨a,d,he,hb⟩ := ih (fun i hi => hs i (List.mem_cons_of_mem j hi))
      (u+j) (by
        have := abs_lt.mp (lt_of_le_of_ne hu he)
        rw [abs_le]
        omega) h
    refine ⟨j :: a,d,by rw [he,List.cons_append],?_⟩
    rwa [List.sum_cons, ← add_assoc]

lemma exit_prefix {p : Trail} (hp : p ∈ routes n (marks b) 0 s y)
    (hr : 0 ≤ r) (hout : ¬ Within k y r p) :
    ∃ a d, p.1 = a ++ d ∧
      (y + a.sum = y + (⌊r⌋₊:ℕ) ∨ y + a.sum = y - (⌊r⌋₊:ℕ)) := by
  have hex : ∃ l m, p.1 = l ++ m ∧ r < distance (y + l.sum) y := by
    cases k with
    | start =>
      refine ⟨p.1,[],(List.append_nil _).symm,?_⟩
      rw [← path_start hp]
      exact lt_of_not_ge hout
    | path =>
      simp only [Within,not_forall,not_le] at hout
      obtain ⟨a,d,h₁,h₂⟩ := hout
      exact ⟨a,d,h₁,h₂⟩
  obtain ⟨l,m,he,hd⟩ := hex
  have h := (Nat.floor_le hr).trans_lt hd
  simp only [distance, Int.cast_add, add_sub_cancel_left, ← Int.cast_abs] at h
  have hh : (⌊r⌋₊ : ℤ) < |0 + l.sum| := by rw [zero_add]; exact_mod_cast h
  obtain ⟨a,d,hl,hb⟩ := first_hit ⌊r⌋₊ l (fun j hj => steps_small hp j
    (by rw [he]; exact List.mem_append_left _ hj)) 0 (by simp) hh
  exact ⟨a,d ++ m,by rw [he,hl,List.append_assoc],by omega⟩

end TetrominoDeposition.Endgame
