/-
Le Chen. The canonical panel. On (-t,0) the greatest reward from an output site is the
flat score of the second stored half. No probability. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.Reader
public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Cell.FlatScore

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.SelectedInputs

open Cell (AxisZ)
open Graphical (Counts good Time)
open Selected (Greatest)

/-- The first half is not read. -/
lemma canonical_greatest (A : PassageAgreement) {n : Counts} (hn : good n) (b : Cell.Bits)
    (h : Cell.RecordZ) (t : Time) (i : ℤ) :
    Greatest (Diameter.panel (-(t:ℝ)) t (h, Cell.storeField (Cell.fieldOf n b))) i
      (Cell.lineScore n (Cell.marks b) i (Cell.initialWindow t) .output 0) := by
  have hset := (A n hn b h 0 t zero_le i).1
  have hmax := Cell.profile_max (b := Cell.marks b) (s := 0) (t := t) (y := i) hn
    (fun x : ℤ => (0:ℝ) * (x:ℝ))
  have haff := Cell.affine_height hn (Cell.marks b) t i 0
  rw [zero_mul, sub_zero] at haff
  rw [← haff]
  have conv : ∀ p : History,
      Diameter.panel (-(t:ℝ)) t (h, Cell.storeField (Cell.fieldOf n b)) p ↔
        p.Across (h, Cell.storeField (Cell.fieldOf n b)) none
          (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := fun p => by
    simp only [Diameter.panel, neg_add_cancel, NNReal.coe_zero, neg_zero]
  constructor
  · obtain ⟨w, hw, he⟩ := hmax.1
    rw [← hset] at hw
    obtain ⟨p, hp, hs, rfl⟩ := hw
    refine ⟨p, (conv p).mpr hp, hs, ?_⟩
    rw [← he]
    simp only [Cell.offer, zero_mul, zero_add]
  · rintro _ ⟨p, hp, hs, rfl⟩
    have hw : (p.word, p.finish, p.reward) ∈
        Graphical.routes n (Cell.marks b) 0 t i := by
      rw [← hset]
      exact ⟨p, (conv p).mp hp, hs, rfl⟩
    have := hmax.2 (mem_image_of_mem _ hw)
    simpa only [Cell.offer, zero_mul, zero_add] using this

end TetrominoDeposition.Shells.SelectedInputs
