/-
Le Chen. Detecting jumps by the increment of one coloured stream. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridCover
public import TetrominoDeposition.Shells.Selected.PatchSample
public import TetrominoDeposition.Cell.Recursion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

open Selected (HalfJump GoodHalf)

variable {x : RecordZ} {l r : ℝ}

private lemma grid_stream (hx : GoodHalf x) (z : Tag) :
    Graphical.regular (fun i u => (x (i,z.2) u).toNat) := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  simp only [Cell.storeField,Cell.fieldOf,Int.toNat_natCast]
  exact ((Cell.decomposition n hn b).2 z.2).1

private lemma grid_jump_time (hx : GoodHalf x) (z : Tag) (hlr : l ≤ r) :
    0 < gridCount x z l r ↔ ∃ t ∈ Ioc l.toNNReal r.toNNReal, HalfJump x t z := by
  have hr := grid_stream hx z
  have hs := Real.toNNReal_mono hlr
  have hm := (hr z.1).2.1 hs
  have h := (Cell.silent_iff (i := z.1) (b := fun _ => false) hr hs).not
  simp only [Cell.cover_iff] at h
  push Not at h
  rw [show (∃ t ∈ Ioc l.toNNReal r.toNNReal, HalfJump x t z) ↔
        (x z l.toNNReal).toNat ≠ (x z r.toNNReal).toNat from h]
  unfold gridCount
  change (x z l.toNNReal).toNat ≤ (x z r.toNNReal).toNat at hm
  omega

lemma grid_jump (hx : GoodHalf x) (z : Tag) (hlr : l ≤ r) :
    0 < gridCount x z l r ↔
      ∃ t : ℝ, 0 < t ∧ t ∈ Ioc l r ∧ HalfJump x t.toNNReal z := by
  rw [grid_jump_time hx z hlr]
  constructor
  · rintro ⟨u,⟨hl,hu⟩,hj⟩
    have hp : 0 < u := hj.1
    refine ⟨u,NNReal.coe_pos.mpr hp,⟨?_,(Real.le_toNNReal_iff_coe_le' hp).mp hu⟩,?_⟩
    · exact (Real.toNNReal_le_iff_le_coe.mp hl.le).lt_of_ne fun he =>
        hl.ne (by rw [he,Real.toNNReal_coe])
    · rwa [Real.toNNReal_coe]
  · rintro ⟨t,ht,⟨hl,hr⟩,hj⟩
    exact ⟨_,⟨(Real.toNNReal_lt_toNNReal_iff ht).mpr hl,Real.toNNReal_mono hr⟩,hj⟩

end TetrominoDeposition.Shells.Interior
