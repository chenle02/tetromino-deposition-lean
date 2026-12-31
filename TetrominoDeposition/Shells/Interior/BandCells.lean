/-
Le Chen. Disjoint observable choices of the weights and all exterior prices. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandData

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {s t a b : ℝ} {f g : Layer → Layer} {J : Set ℤ}

lemma Wing.cells (h : Wing s t a b f g) (hj : J.Finite) (v d : ℝ) (k : ℕ) :
    ∃ A : BandData → Set AxisZ, Cells s t A ∧
      (∀ X, RegularAxis X → ∀ u, X ∈ A u → Match a b v d f g J k u X) ∧
      (∀ X, RegularAxis X → Cutting X → FiniteSearch X → Light a b v d J X k →
        ∃ u, X ∈ A u) := by
  choose E he hr using h.data J v d k
  obtain ⟨A,ha,hsub,hall⟩ := cells_choose E he
  refine ⟨A,ha,fun X hx u hu => ((hr u).2 X hx).mp (hsub _ hu),?_⟩
  intro X hx hc hs hl
  obtain ⟨l,hf,hc'⟩ := label_exists hl h.order hs hc hj
  choose U hU using fun j =>
    outer_exists (a := f (l.cut a b j)) (b := g (l.cut a b j)) hs hj
  exact hall X ⟨⟨l,U⟩,((hr _).2 X hx).mpr ⟨hf,hc',hU⟩⟩

end TetrominoDeposition.Shells.Interior
