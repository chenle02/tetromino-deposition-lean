/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidFamily

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

/-- Fixed numerical order on words. -/
def avoidWinner (u : ℝ) (A : Set (List ℤ)) (l : List ℤ) :=
  l ∈ A ∧ ∀ k ∈ A, wordPay u k ≤ wordPay u l ∧
    (wordPay u k = wordPay u l → Encodable.encode l ≤ Encodable.encode k)

lemma avoid_unique {A : Set (List ℤ)} (hl : avoidWinner u A l) :
    uniqueAt (avoidWinner u A) l := by
  refine ⟨hl,fun k hk => ?_⟩
  have ha := hk.2 l hl.1
  have hb := hl.2 k hk.1
  have he := ha.1.antisymm hb.1
  exact Encodable.encode_injective ((ha.2 he).antisymm (hb.2 he.symm))

lemma avoid_winner (u : ℝ) {A : Set (List ℤ)} (ha : A.Finite) (hne : A.Nonempty) :
    ∃ l, avoidWinner u A l := by
  obtain ⟨k,hk,ht⟩ := Set.exists_max_image A (wordPay u) ha hne
  let S := {i ∈ A | wordPay u i = wordPay u k}
  have hs : S.Finite := ha.subset fun _ h => h.1
  obtain ⟨l,hl,hm⟩ := Set.exists_min_image S Encodable.encode hs ⟨k,hk,rfl⟩
  exact ⟨l,hl.1,fun j hj => ⟨(ht j hj).trans_eq hl.2.symm,
    fun he => hm j ⟨hj,he.trans hl.2⟩⟩⟩

lemma avoid_greatest {A : Set (List ℤ)} (hl : avoidWinner u A l) :
    IsGreatest (wordPay u '' A) (wordPay u l) := by
  refine ⟨mem_image_of_mem _ hl.1,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact (hl.2 _ hk).1

end Chord

end TetrominoDeposition.Cell
