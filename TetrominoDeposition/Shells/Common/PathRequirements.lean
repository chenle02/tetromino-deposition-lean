/-
Le Chen. Read the simultaneous requirements on regular records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PathRead
public import TetrominoDeposition.Shells.Common.PathLocal

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Transfers (success_reads two_uses_reads)

lemma requirements_read {v B W m u y b L h : ℝ} (hv : 0 ≤ v) (hW : 4 ≤ W)
    (hh : 0 < h) (hx : 0 < h-m*B) (hL : 0 < L) :
    ∃ H, Reads (Requirements v B W m u y b L h) H ∧
      (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H) := by
  obtain ⟨A,hA,ha⟩ := success_reads (a := u) (b := u+b) (r := W+1) (y := y) hv hh
  obtain ⟨C,hC,hc⟩ := two_uses_reads (a := u) (b := u+b) (r := 3*W) (y := y) (z := y) hv hx
  obtain ⟨E,hE,he⟩ := Path.failure_reads (u := u) (y := y) (b := b) hv hW hL
  let H := A ∩ (Cᶜ ∩ Eᶜ)
  have hr : Reads (Requirements v B W m u y b L h) H := by
    refine ⟨hA.inter (hC.compl.inter hE.compl),fun X hX => ?_⟩
    change (X ∈ A ∧ X ∉ C ∧ X ∉ E) ↔ _
    rw [ha X hX,hc X hX,he X hX]
    constructor
    · rintro ⟨hp,hn,hf⟩
      exact ⟨hp,fun p hs => le_of_not_gt fun hbad => hf ⟨p,hs,.inl hbad⟩,hn,
        fun p hs hw => le_of_not_gt fun hbad => hf ⟨p,hs,.inr ⟨hw,hbad⟩⟩⟩
    · rintro ⟨hp,hu,hn,hd⟩
      refine ⟨hp,hn,?_⟩
      rintro ⟨p,hs,hh|⟨hw,hh⟩⟩
      · exact hh.not_ge (hu p hs)
      · exact hh.not_ge (hd p hs hw)
  refine ⟨H,hr,?_⟩
  intro X Y hX hY hxy
  have hagree : Path.Agree u b y W X Y := hxy
  apply propext
  change X ∈ H ↔ Y ∈ H
  rw [hr.2 X hX,hr.2 Y hY]
  exact ⟨hagree.requirements hW,hagree.symm.requirements hW⟩

end TetrominoDeposition.Shells.Common
