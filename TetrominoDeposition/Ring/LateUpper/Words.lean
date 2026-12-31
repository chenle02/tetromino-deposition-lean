/-
Le Chen. The word of a block vector, split at one block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Mix
public import Mathlib.Data.List.Flatten

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.LateUpper

variable {α : Type*} {k : ℕ}

/-- The blocks before block i, in order. -/
def pre (i : ℕ) (w : Fin k → List α) : List α := ((List.ofFn w).take i).flatten

/-- The blocks after block i, in order. -/
def post (i : ℕ) (w : Fin k → List α) : List α := ((List.ofFn w).drop (i + 1)).flatten

lemma flatten_split (i : Fin k) (w : Fin k → List α) :
    (List.ofFn w).flatten = pre i w ++ w i ++ post i w := by
  have hl : (i : ℕ) < (List.ofFn w).length := by simp
  conv_lhs => rw [← List.take_append_drop i (List.ofFn w), List.drop_eq_getElem_cons hl]
  simp [pre, post, List.flatten_append, List.append_assoc]

lemma pre_congr {i : ℕ} {w w' : Fin k → List α} (h : ∀ j : Fin k, j.val < i → w j = w' j) :
    pre i w = pre i w' := by
  unfold pre
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  simp only [List.length_take, List.length_ofFn] at h1
  exact h ⟨j, by omega⟩ (by simp; omega)

lemma post_congr {i : ℕ} {w w' : Fin k → List α} (h : ∀ j : Fin k, i < j.val → w j = w' j) :
    post i w = post i w' := by
  unfold post
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  simp only [List.length_drop, List.length_ofFn] at h1
  exact h ⟨i + 1 + j, by omega⟩ (by simp; omega)

lemma flatten_mix_succ (i : Fin k) (w x : Fin k → List α) :
    (List.ofFn (mix (i.val + 1) w x)).flatten = pre i w ++ w i ++ post i x := by
  rw [flatten_split i]
  have h1 : pre i (mix (i.val + 1) w x) = pre i w :=
    pre_congr fun j hj => by simp [mix, Nat.lt_succ_of_lt hj]
  have h2 : post i (mix (i.val + 1) w x) = post i x :=
    post_congr fun j hj => by simp [mix, Nat.not_lt.2 (Nat.succ_le_of_lt hj)]
  rw [h1, h2]
  simp [mix]

lemma flatten_mix (i : Fin k) (w x : Fin k → List α) :
    (List.ofFn (mix i w x)).flatten = pre i w ++ x i ++ post i x := by
  rw [flatten_split i]
  have h1 : pre i (mix i w x) = pre i w := pre_congr fun j hj => by simp [mix, hj]
  have h2 : post i (mix i w x) = post i x :=
    post_congr fun j hj => by simp [mix, Nat.not_lt.2 hj.le]
  rw [h1, h2]
  simp [mix]

lemma pre_sublist (i : ℕ) (w : Fin k → List α) : (pre i w).Sublist (List.ofFn w).flatten :=
  (List.take_sublist _ _).flatten

lemma post_sublist (i : ℕ) (w : Fin k → List α) : (post i w).Sublist (List.ofFn w).flatten :=
  (List.drop_sublist _ _).flatten

lemma block_sublist (i : Fin k) (w : Fin k → List α) : (w i).Sublist (List.ofFn w).flatten :=
  List.sublist_flatten_of_mem (by simp)

lemma pre_eq (i : Fin k) (w : Fin k → List α) :
    pre i w = (List.ofFn fun j : Fin i => w ⟨j, lt_trans j.2 i.2⟩).flatten := by
  unfold pre
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp

end TetrominoDeposition.Ring.LateUpper
