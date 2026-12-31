/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsRecover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

variable {n j K L : ℕ}

abbrev Entry (n j : ℕ) := (Fin (j+1) → Fin n) × (Fin (j+1) → ℤ)

def encode (q : Entry n j) :=
  ((Finset.univ.image q.1, q.2 0), Finset.univ.image (position q.2))

def records (n j K L : ℕ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (j+1) ×ˢ shifts K) ×ˢ
    (Finset.range (2*L+(j+1))).powersetCard (j+1)

lemma fits : MapsTo encode (stripLists n j K L) (↑(records n j K L)) := by
  intro q hq
  obtain ⟨h,hk,hl⟩ := hq
  refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,hk 0⟩,?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ h.injective).trans (by simp)⟩
  · refine Finset.mem_powersetCard.mpr ⟨?_,(Finset.card_image_of_injective _
      (position_strict q.2).injective).trans (by simp)⟩
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (position_lt hl i)

lemma same_image {α : Type} [LinearOrder α] {f g : Fin (j+1) → α}
    (hf : StrictMono f) (hg : StrictMono g)
    (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hc : (Finset.univ.image g).card = j+1 :=
    (Finset.card_image_of_injective _ hg.injective).trans (by simp)
  apply (Finset.orderEmbOfFin_unique hc (f:=f) ?_ hf).trans
  · exact (Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image_of_mem g
      (Finset.mem_univ i)) hg).symm
  · intro i
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

end StripLists

end TetrominoDeposition.Cell
