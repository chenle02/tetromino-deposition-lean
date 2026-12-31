/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoxExitTarget
public import TetrominoDeposition.Cell.PriceGainClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The readout with terminal reward |j| bounds the reach of every prefix. -/
def budget (n : Counts) (B : Bits) (t : Time) (y : ℤ) : ℝ :=
  flow realStep n (marks B) 0 (fun j => |(j:ℝ)|) t y

def floorAt (Z : Board) (a : ℝ) : Prop :=
  ∀ j, Z j ≠ ⊥ → (a : Value) ≤ Z j

lemma spread_floorAt {Z : Board} (g : floorAt Z a) (i : ℤ) (e : Bool) :
    floorAt (spread Z i e) a := by
  intro j h
  by_cases hj : Z j = ⊥
  · by_cases hi : Z i = ⊥
    · rw [spread_inert hi] at h
      exact (h hj).elim
    by_cases he : j = i
    · exact (hi (he ▸ hj)).elim
    by_cases hm : e = true ∧ (j = i-1 ∨ j = i+1)
    · rw [hm.1,at_neighbor Z hm.2]
      exact (g i hi).trans (le_max_right _ _)
    rw [at_other Z he (by grind)] at h
    exact (h hj).elim
  · exact (g j hj).trans (spread_floor _ _ _ _)

lemma search_floor (v : List Letter) (y : ℤ) (a : ℝ) :
    floorAt (search y a v) a := by
  induction v using List.reverseRecOn with
  | nil =>
    intro j h
    change source y a j ≠ ⊥ at h
    change (a:Value) ≤ source y a j
    by_cases e : j = y
    · simp [source,e]
    · exact (h (by simp [source,e])).elim
  | append_singleton v z ih =>
    rw [search,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact spread_floorAt ih z.1 z.2

lemma sticky_bound (B : Bits) (J : List Key) (h : Profile ℝ) :
    (letters B J).foldr readRow h ≤ (letters (fun _ => true) J).foldr readRow h := by
  induction J with
  | nil => exact le_rfl
  | cons z J ih =>
    simp only [letters,List.map_cons,List.foldr_cons]
    refine le_trans (mono_row (z.1,B z) ih) ?_
    intro i
    simp only [readRow]
    split
    · cases B z
      · exact le_max_left _ _
      · exact le_rfl
    · exact le_rfl

lemma search_budget {v : List Letter} {l r : ℤ}
    (hn : good n) (h : readsOn l r n B t v)
    (he : search y a v j ≠ ⊥) : |(j:ℝ)| ≤ budget n (fun _ => true) t y := by
  let f := fun i : ℤ => |(i:ℝ)|
  have hh := (wordDuality.1 v y a f).2 ⟨j,rfl⟩
  have hu := (add_le_add (search_floor v y a j he)
    (le_refl ((f j : ℝ) : Value))).trans hh
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at hu
  obtain ⟨J,hJ,rfl⟩ := h
  exact (le_of_add_le_add_left hu).trans ((sticky_bound B J f y).trans
    (hJ.bounded hn (fun _ => true) f y))

end Competition

end TetrominoDeposition.Cell
