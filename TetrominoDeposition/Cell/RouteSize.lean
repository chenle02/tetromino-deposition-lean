/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.RouteSearch
public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}
variable {b : Marks} {cs : List ℤ} {w : Set Time}

lemma all_fit (b : Marks) : offsetsFit b outputs inputs :=
  fun _ _ hj _ hc => ⟨footprint_range _ _ hj,readers_range hc⟩

lemma cell_fit (B : Bits) : offsetsFit (marks B) {0} {-1,0,1} := by
  intro i j hj c hc
  change j ∈ footprint (cell (B i)) at hj
  change c ∈ readers (cell (B i)) at hc
  rw [(cell_data _).1] at hj
  rw [(cell_data _).2.1] at hc
  refine ⟨hj,?_⟩
  split at hc
  · exact hc
  · simp_all

lemma route_size (h : Route n b s y w cs x q) :
    |x-y| ≤ 4 * (cs.length : ℤ) ∧ |q| ≤ 4 * (cs.length : ℤ) := by
  induction h with
  | stop => simp
  | @step y w u a g c rest x q _ _ hit _ read _ ih =>
    have hd := child_distance (x := y) (a := a) hit read
    have hw := (step_bounds _ _ hit).2.2 c read
    rw [abs_le] at hd
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,abs_le] at ih ⊢
    omega

lemma cell_size {B : Bits} (h : Route n (marks B) s y w cs x q) :
    |x-y| ≤ (cs.length : ℤ) ∧ 0 ≤ q ∧ q ≤ (cs.length : ℤ) := by
  induction h with
  | stop => simp
  | @step y w u a g c rest x q _ fire hit _ read _ ih =>
    obtain ⟨hj,hc⟩ := fits_launch (cell_fit B) fire hit read
    simp only [Finset.mem_singleton, Finset.mem_insert] at hj hc
    have hw : weight g (y-a) c = if c = 0 then 1 else 0 := by
      rw [hj,← fire.2]
      rw [← fire.2] at read
      exact (cell_data _).2.2 c read
    rw [hw]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,abs_le] at ih ⊢
    split <;> omega

theorem route_bounds : RouteBounds := by
  intro n b s t y cs x q h
  obtain ⟨hd,hw⟩ := route_size h
  refine ⟨hd,hw,fun side => ⟨route_search (all_fit b) h side,?_⟩⟩
  rintro B rfl
  exact ⟨route_search (cell_fit B) h side,cell_size h⟩

end TetrominoDeposition.Cell
