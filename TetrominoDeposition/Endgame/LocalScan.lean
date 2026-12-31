/-
Le Chen. Read a route from the marked counts at its visited sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

def inRow (n : Counts) (T : Time) (y : ℤ) (w : Set Time) (j : ℕ) :=
  j < n y T ∧ arrival n y T j ∈ w

def latestRow (n : Counts) (T : Time) (y : ℤ) (w : Set Time) (j : ℕ) :=
  inRow n T y w j ∧ ∀ l, inRow n T y w l → arrival n y T l ≤ arrival n y T j

/-- A countable test. No claim of regularity is required to evaluate it. -/
def scan (n : Counts) (b : Bits) (T : Time) :
    ℤ → Set Time → List ℤ → ℤ → ℤ → Prop
  | y, w, [], x, q => x = y ∧ q = 0 ∧ ∀ j, ¬ inRow n T y w j
  | y, w, a :: l, x, q =>
    ∃ j, latestRow n T y w j ∧ a ∈ readers (cell (b (y,j))) ∧
      scan n b T (y+a) (Ioo 0 (arrival n y T j)) l x
        (q - weight (cell (b (y,j))) 0 a)

lemma row_ring (hn : regular n) (hw : ∀ u ∈ w, u ≤ t) (hu : u ∈ w)
    (hr : ring n y u) : ∃ j, inRow n t y w j ∧ arrival n y t j = u := by
  obtain ⟨hl,he⟩ := arrival_of_ring hn hr (hw _ hu)
  exact ⟨_,⟨hl,he.symm ▸ hu⟩,he⟩

lemma row_none (hn : regular n) (hw : ∀ u ∈ w, u ≤ t) :
    (∀ j, ¬ inRow n t y w j) ↔ ∀ u ∈ w, ¬ cover n (marks b) y u := by
  constructor
  · intro no u hu hc
    obtain ⟨j,hj,-⟩ := row_ring hn hw hu (cover_iff.mp hc)
    exact no j hj
  · intro no j hj
    exact no _ hj.2 (cover_iff.mpr (arrival_spec hn hj.1).1)

lemma latest_row (hn : regular n) {j : ℕ} (hw : ∀ u ∈ w, u ≤ t)
    (hj : latestRow n t y w j) :
    Last n (marks b) y w (arrival n y t j) y (cell (b (y,j))) := by
  refine ⟨hj.1.2,stamp_spec (p := (y,j)) hn hj.1.1 _,?_,?_⟩
  · simp [(cell_data _).1]
  intro v hv hc
  obtain ⟨l,hl,he⟩ := row_ring hn hw hv (cover_iff.mp hc)
  exact he ▸ hj.2 l hl

end TetrominoDeposition.Endgame
