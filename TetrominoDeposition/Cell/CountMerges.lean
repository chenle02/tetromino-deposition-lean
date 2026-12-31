/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ListMerges

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {E : Type} [DecidableEq E] {f : E → Bool} {A B W : List E}

lemma push_merge_left (hw : W ∈ merges A B) (a : E) : a::W ∈ merges (a::A) B := by
  cases B with
  | nil => simpa only [merges_right,Finset.mem_singleton,List.cons.injEq,true_and] using hw
  | cons b B => exact merges_cons.mpr (.inl ⟨_,hw,rfl⟩)

lemma push_merge_right (hw : W ∈ merges A B) (b : E) : b::W ∈ merges A (b::B) := by
  cases A with
  | nil => simpa only [merges_left,Finset.mem_singleton,List.cons.injEq,true_and] using hw
  | cons a A => exact merges_cons.mpr (.inr ⟨_,hw,rfl⟩)

lemma split_merged (W : List E) (f : E → Bool) :
    W ∈ merges (W.filter f) (W.filter (fun z => !(f z))) := by
  induction W with
  | nil => simp [merges_left]
  | cons x W ih =>
    cases h : f x
    · simpa [h] using push_merge_right ih x
    · simpa [h] using push_merge_left ih x

lemma count_merges (ha : ∀ x ∈ A, f x = true) (hb : ∀ x ∈ B, f x = false) :
    (merges A B).card = (A.length + B.length).choose B.length := by
  induction A generalizing B with
  | nil => simp [merges_left]
  | cons a A ih =>
    induction B with
    | nil => simp [merges_right]
    | cons b B jh =>
      have hne : a ≠ b := by
        intro he
        have hh := ha a (by simp)
        rw [he,hb b (by simp)] at hh
        contradiction
      have hd : Disjoint ((merges A (b::B)).image (a :: ·))
          ((merges (a::A) B).image (b :: ·)) := by
        refine Finset.disjoint_left.mpr ?_
        intro W hl hr
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hr
        exact hne (List.cons.inj hv).1.symm
      have h (x : E) : Injective (fun Y : List E => x::Y) := fun _ _ e => (List.cons.inj e).2
      rw [merges,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (h a),
        Finset.card_image_of_injective _ (h b),ih (fun _ e => ha _ (List.mem_cons_of_mem _ e)) hb,
        jh (fun _ e => hb _ (List.mem_cons_of_mem _ e))]
      simp only [List.length_cons,Nat.add_succ,Nat.succ_add]
      rw [Nat.choose_succ_succ (A.length+B.length).succ B.length, Nat.add_comm]

end Competition

end TetrominoDeposition.Cell
