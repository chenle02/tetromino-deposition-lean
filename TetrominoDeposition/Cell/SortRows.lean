/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.RowEffect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

def opposite (p : ℤ → Bool) (i : ℤ) := !(p i)

lemma rows_add (p : ℤ → Bool) (A B : List Letter) :
    rows p (A ++ B) = rows p A ++ rows p B := List.filter_append A B

lemma rows_mem (hz : z ∈ rows p A) : z ∈ A ∧ p z.1 = true := List.mem_filter.mp hz

lemma opposite_mem (hz : z ∈ rows (opposite p) A) : z ∈ A ∧ p z.1 = false :=
  ⟨(rows_mem hz).1,by simpa [opposite] using (rows_mem hz).2⟩

lemma separatedRows.sub (hs : separatedRows p A) (h : ∀ z ∈ B, z ∈ A) :
    separatedRows p B :=
  fun i hi j hj => hs i (h i hi) j (h j hj)

lemma separatedRows.sort (hs : separatedRows p A) :
    RowEffect A (rows p A ++ rows (opposite p) A) := by
  induction A with
  | nil => exact .refl _
  | cons z A ih =>
    have ht := (ih (hs.sub fun _ h => List.mem_cons_of_mem _ h)).cons z
    cases he : p z.1 with
    | true =>
      have hp : p z.1 = true := he
      simpa [rows,opposite,hp] using ht
    | false =>
      have g : ∀ w ∈ rows p A, distant z w := by
        intro w hw
        exact hs z (by simp) w (List.mem_cons_of_mem _ (rows_mem hw).1)
          (by rw [he,(rows_mem hw).2]; decide)
      simpa [rows,opposite,he] using ht.trans (move_row z g _)

lemma opposite_parts (p : ℤ → Bool) (A : List Letter) :
    rows p (rows (opposite p) A) = [] ∧
    rows (opposite p) (rows (opposite p) A) = rows (opposite p) A := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons z A ih =>
    cases h : p z.1 <;> simp [rows,opposite,h] at ih ⊢

lemma sort_suffix (hs : separatedRows p (A ++ z::B)) :
    RowEffect (rows (opposite p) A ++ B) (rows p B ++ rows (opposite p) (A ++ B)) := by
  have ht : separatedRows p (rows (opposite p) A ++ B) := by
    apply hs.sub
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · exact List.mem_append_left _ (opposite_mem hl).1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hl)
  have he := ht.sort
  rw [rows_add,rows_add (opposite p), (opposite_parts p A).1,
    (opposite_parts p A).2,List.nil_append,← rows_add] at he
  exact he

end Competition

end TetrominoDeposition.Cell
