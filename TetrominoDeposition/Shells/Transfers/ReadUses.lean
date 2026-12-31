/-
Le Chen. Measurable versions of free success and separate-use success. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadTight
public import TetrominoDeposition.Shells.Transfers.ReadCollision

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Graphical (test_exists)

lemma success_reads {v a b r x y : ℝ} (hv : 0 ≤ v) (hx : 0 < x) :
    ∃ B, Reads (fun X => ∃ p, Success v a b r x y X p) B := by
  refine ⟨{X | ∃ i, X ∈ segmentSet v a b r x y i},
    test_exists (segmentSet_meas v a b r x y),fun X hX => ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,(segmentSet_iff hX).mp hi⟩
  · rintro ⟨p,hp⟩
    obtain ⟨i,hi,_⟩ := segmentSet_of_success hX hv hx hp
    exact ⟨i,hi⟩

lemma two_uses_reads {v a b r x y z : ℝ} (hv : 0 ≤ v) (hx : 0 < x) :
    ∃ A, Reads (TwoUses v a b r x y z) A := by
  refine ⟨{X | ∃ i j, X ∈ segmentSet v a b r x y i ∧
    X ∈ segmentSet v a b r x z j ∧ X ∉ collision i j},?_,fun X hX => ?_⟩
  · exact test_exists fun i => test_exists fun j =>
      (segmentSet_meas v a b r x y i).inter
        ((segmentSet_meas v a b r x z j).inter (collision_meas i j).compl)
  constructor
  · rintro ⟨i,j,hi,hj,hs⟩
    exact ⟨_,_,(segmentSet_iff hX).mp hi,(segmentSet_iff hX).mp hj,no_collision_iff.mp hs⟩
  · rintro ⟨p,q,hp,hq,hs⟩
    obtain ⟨i,hi,he⟩ := segmentSet_of_success hX hv hx hp
    obtain ⟨j,hj,hf⟩ := segmentSet_of_success hX hv hx hq
    refine ⟨i,j,hi,hj,no_collision_iff.mpr ?_⟩
    unfold History.SeparateUses History.Uses
    rw [he,hf]
    exact hs

end TetrominoDeposition.Shells.Transfers
