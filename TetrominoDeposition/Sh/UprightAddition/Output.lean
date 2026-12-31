/-
Le Chen. T:sh-order, I11c. The simultaneous output is measurable and reads only the larger
box. Book, Chapter 20. Adapts Shells.Common.PathLocal and PathRequirements.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Violations

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common.Path (Agree)
variable {A : Payment} {u b y W w v h B m L : ℝ} {X Y : AxisZ} {p : History}

lemma agree_high (he : Agree u b y W X Y) (hw : w ≤ 3*W)
    (hp : High A v u (u+b) w h y X p) : High A v u (u+b) w h y Y p := by
  have hs := he.segment hw (p := p) ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hp.2.2.2.2⟩

lemma agree_requirements (he : Agree u b y W X Y) (hW : 4 ≤ W)
    (hr : Requirements A v B W m u y b L h X) : Requirements A v B W m u y b L h Y := by
  obtain ⟨⟨p,hp⟩,hu,hn,hd⟩ := hr
  refine ⟨⟨p,agree_high he (by linarith) hp⟩,
    fun q hq => hu q (he.symm.segment le_rfl hq),?_,
    fun q hq => hd q (he.symm.segment le_rfl hq)⟩
  rintro ⟨q,r,hq,hr,hsep⟩
  exact hn ⟨q,r,agree_high he.symm le_rfl hq,agree_high he.symm le_rfl hr,hsep⟩

lemma requirements_read (A : Payment) {v B W m u y b L h : ℝ} (hv : 0 ≤ v) (hW : 4 ≤ W)
    (hh : 0 < h) (hx : 0 < h-m*B) (hL : 0 < L) :
    ∃ H, Reads (Requirements A v B W m u y b L h) H ∧
      (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H) := by
  obtain ⟨F,hA,ha⟩ := success_reads A (a := u) (b := u+b) (r := W+1) (y := y) hv hh
  obtain ⟨C,hC,hc⟩ := two_uses_reads A (a := u) (b := u+b) (r := 3*W) (y := y) (z := y) hv hx
  obtain ⟨E,hE,he⟩ := failure_reads A (u := u) (y := y) (b := b) hv hW hL
  let H := F ∩ (Cᶜ ∩ Eᶜ)
  have hr : Reads (Requirements A v B W m u y b L h) H := by
    refine ⟨hA.inter (hC.compl.inter hE.compl),fun X hX => ?_⟩
    change (X ∈ F ∧ X ∉ C ∧ X ∉ E) ↔ _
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
  have hagree : Agree u b y W X Y := hxy
  apply propext
  change X ∈ H ↔ Y ∈ H
  rw [hr.2 X hX,hr.2 Y hY]
  exact ⟨agree_requirements hagree hW,agree_requirements hagree.symm hW⟩

end TetrominoDeposition.Sh.A3
