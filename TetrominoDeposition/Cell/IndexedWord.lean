/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentReadTarget
public import TetrominoDeposition.Cell.SelectedParent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

/-- Test only integer arrival indices visible by T. -/
def atIndex (n : Counts) (T : Time) (w : Set Time) (y : ℤ) (i : ℕ) : Prop :=
  i < n y T ∧ arrival n y T i ∈ w

def indexedPath (n : Counts) (C : Parents) (T : Time) :
    Set Time → ℤ → List ℤ → Prop
  | w, y, [] => ∀ i, ¬ atIndex n T w y i
  | w, y, c::l => ∃ i, atIndex n T w y i ∧
      (∀ j, atIndex n T w y j → arrival n y T j ≤ arrival n y T i) ∧
      c = C (y,i) ∧ indexedPath n C T (w ∩ Iio (arrival n y T i)) (y+c) l

lemma indexed_iff (hn : regular n) (hw : w ⊆ Iic T) :
    indexedPath n C T w y l ↔ follows n C w y l := by
  induction l generalizing y w with
  | nil =>
    constructor
    · intro h u hu hr
      obtain ⟨hi,he⟩ := arrival_of_ring hn hr (show u ≤ T from hw hu)
      exact h _ ⟨hi,he.symm ▸ hu⟩
    · intro h i hi
      exact h _ hi.2 (arrival_spec hn hi.1).1
  | cons c l ih =>
    constructor
    · rintro ⟨i,ha,hm,hc,ht⟩
      obtain ⟨hr,hl⟩ := arrival_spec hn ha.1
      refine ⟨_,ha.2,hr,?_,by rw [hl,hc],(ih (inter_subset_left.trans hw)).mp ht⟩
      intro u hu hg
      obtain ⟨hj,he⟩ := arrival_of_ring hn hg (show u ≤ T from hw hu)
      exact he.ge.trans (hm _ ⟨hj,he.symm ▸ hu⟩)
    · rintro ⟨u,hu,hr,hm,hc,ht⟩
      obtain ⟨hi,he⟩ := arrival_of_ring hn hr (show u ≤ T from hw hu)
      refine ⟨_,⟨hi,he.symm ▸ hu⟩,?_,hc,?_⟩
      · exact fun j hj => (hm _ hj.2 (arrival_spec hn hj.1).1).trans_eq he.symm
      · rw [he]
        exact (ih (inter_subset_left.trans hw)).mpr ht

end TetrominoDeposition.Cell
