/-
Le Chen. Redraw proof, the replay bound on words: a word against the same word with some of
its letters deleted, and the height of a shallow search. Book, Chapter 15 (E:fixed-replay).
The book replays a path; here both fields are compared with the word that has no letter of the
box.
-/
module

public import TetrominoDeposition.Cell.SpatialWords

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {W : List Letter} {f g G : Profile ℝ} {z : Letter} {c m m₀ : ℝ}

/-! ### One letter -/

lemma readRow_shift (z : Letter) (h : ∀ i, g i ≤ f i + c) (i : ℤ) :
    readRow z g i ≤ readRow z f i + c := by
  have e : readRow z (fun j => f j + c) i = readRow z f i + c := by
    unfold readRow
    split_ifs
    · rw [add_right_comm, max_add_add_right, max_add_add_right]
    · rw [add_right_comm]
    · rfl
  exact (mono_row z (show g ≤ fun j => f j + c from h) i).trans_eq e

/-! ### Words -/

lemma fold_le (W : List Letter) (f : Profile ℝ) (i : ℤ) : f i ≤ W.foldr readRow f i := by
  induction W with
  | nil => exact le_rfl
  | cons z W ih => exact ih.trans (readRow_le z _ i)

lemma fold_mono (W : List Letter) (h : ∀ i, f i ≤ g i) (i : ℤ) :
    W.foldr readRow f i ≤ W.foldr readRow g i := by
  induction W generalizing i with
  | nil => exact h i
  | cons z W ih => exact mono_row z (fun j => ih j) i

lemma fold_shift (W : List Letter) (h : ∀ i, g i ≤ f i + c) (i : ℤ) :
    W.foldr readRow g i ≤ W.foldr readRow f i + c := by
  induction W generalizing i with
  | nil => exact h i
  | cons z W ih => exact readRow_shift z ih i

/-- The letters of a marked word. -/
def allOf (W : List (Letter × Bool)) : List Letter := W.map Prod.fst

/-- The letters that are not marked. -/
def keptOf (W : List (Letter × Bool)) : List Letter := (W.filter fun z => !z.2).map Prod.fst

/-- Delete the marked letters of a word. If they lie in S, the heights on S
stay below m and the first profile is at least m₀ on S, then every height
drops, by at most m - m₀. -/
theorem fold_deleted (S : Set ℤ) (W : List (Letter × Bool))
    (hS : ∀ z ∈ W, z.2 = true → z.1.1 ∈ S)
    (hm : ∀ i ∈ S, (allOf W).foldr readRow G i ≤ m) (h0 : ∀ i ∈ S, m₀ ≤ G i) (i : ℤ) :
    (keptOf W).foldr readRow G i ≤ (allOf W).foldr readRow G i ∧
      (allOf W).foldr readRow G i ≤ (keptOf W).foldr readRow G i + max (m - m₀) 0 := by
  induction W generalizing i with
  | nil => exact ⟨le_rfl,le_add_of_nonneg_right (le_max_right _ _)⟩
  | cons z W ih =>
    obtain ⟨z,e⟩ := z
    have hS' : ∀ z ∈ W, z.2 = true → z.1.1 ∈ S := fun w hw => hS w (List.mem_cons_of_mem _ hw)
    have hm' : ∀ i ∈ S, (allOf W).foldr readRow G i ≤ m :=
      fun j hj => (readRow_le z _ j).trans (hm j hj)
    have ih' := ih hS' hm'
    cases e with
    | false =>
      have e₁ : allOf ((z,false) :: W) = z :: allOf W := rfl
      have e₂ : keptOf ((z,false) :: W) = z :: keptOf W := rfl
      rw [e₁, e₂, List.foldr_cons, List.foldr_cons]
      exact ⟨mono_row z (fun j => (ih' j).1) i,readRow_shift z (fun j => (ih' j).2) i⟩
    | true =>
      have e₁ : allOf ((z,true) :: W) = z :: allOf W := rfl
      have e₂ : keptOf ((z,true) :: W) = keptOf W := rfl
      rw [e₁, e₂, List.foldr_cons]
      refine ⟨(ih' i).1.trans (readRow_le z _ i),?_⟩
      by_cases hi : i = z.1
      · have hz : i ∈ S := by rw [hi]; exact hS (z,true) List.mem_cons_self rfl
        have h₁ : readRow z ((allOf W).foldr readRow G) i ≤ m := hm i hz
        have h₂ : m₀ ≤ (keptOf W).foldr readRow G i := (h0 i hz).trans (fold_le _ G i)
        have h₃ := le_max_left (m - m₀) 0
        linarith
      · have e₃ : readRow z ((allOf W).foldr readRow G) i = (allOf W).foldr readRow G i := by
          simp only [readRow, hi, ite_false]
        rw [e₃]; exact (ih' i).2

/-! ### A shallow search -/

lemma deep_cons (k : ℕ) (i : ℤ) (z : Letter) (h : deep k i W) : deep k i (z :: W) := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨U,w,V,rfl,r⟩ := h
    exact ⟨z :: U,w,V,rfl,r⟩

/-- A search with no chain of k+1 launches rises by at most k above the first
profile within 4k sites. -/
theorem fold_shallow (W : List Letter) (k : ℕ) (i : ℤ) (hk : ¬ deep (k+1) i W)
    (hG : ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) → G j ≤ m) : W.foldr readRow G i ≤ m + k := by
  induction W generalizing k i with
  | nil =>
    have := hG i (by simp)
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [List.foldr_nil]; linarith
  | cons z W ih =>
    have hW : ¬ deep (k+1) i W := fun h => hk (deep_cons _ _ z h)
    rw [List.foldr_cons]
    by_cases hz : i = z.1
    · have none : ∀ c ∈ Finset.Icc (-1:ℤ) 4, ¬ deep k (i+c) W := by
        intro c hc h
        refine hk ⟨[],z,W,rfl,0,by simp,by rw [hz]; simp,c,hc,?_⟩
        rw [sub_zero]; exact h
      cases k with
      | zero => exact absurd trivial (none 0 (by simp))
      | succ k =>
        have near : ∀ c : ℤ, |c| ≤ 1 → W.foldr readRow G (i+c) ≤ m + k := by
          intro c hc
          rw [abs_le] at hc
          refine ih k (i+c) (none c (Finset.mem_Icc.2 ⟨hc.1,by omega⟩)) fun j hj => hG j ?_
          rw [abs_le] at hj ⊢
          push_cast
          constructor <;> omega
        have h₀ := near 0 (by simp)
        have h₁ := near (-1) (by simp)
        have h₂ := near 1 (by simp)
        rw [add_zero] at h₀
        rw [← sub_eq_add_neg] at h₁
        have e : readRow z (W.foldr readRow G) i =
            if z.2 then max (W.foldr readRow G i + 1)
              (max (W.foldr readRow G (i-1)) (W.foldr readRow G (i+1)))
            else W.foldr readRow G i + 1 := by
          simp only [readRow, hz, ite_true]
        rw [e]
        push_cast
        split_ifs
        · exact max_le (by linarith) (max_le (by linarith) (by linarith))
        · linarith
    · have e : readRow z (W.foldr readRow G) i = W.foldr readRow G i := by
        simp only [readRow, hz, ite_false]
      rw [e]; exact ih k i hW hG

end Competition

end TetrominoDeposition.Cell
