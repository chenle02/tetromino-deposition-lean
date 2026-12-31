/-
Le Chen. A3, Chapter 20. Relate closed-band tests to square segments and shared departure
keys.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.Model
public import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Anchor (axis used)
open Intervals (before_le le_after)
variable {T : Time} {z : Point} {b R B m W v h L : ℝ} {n : Counts} {p : History}

lemma segment_iff (ht : z.1+b ≤ T) :
    Segment T z b R n p ↔ Common.Segment (z.1-T) b z.2 R (axis n) p := by
  constructor
  · rintro ⟨⟨hp,_⟩,_,hl,hu,hc⟩
    exact ⟨hp,before_le (by linarith),le_after (by linarith),hc⟩
  · rintro ⟨hp,hl,hu,hc⟩
    have hl' : z.1-T ≤ time p.first := Prod.Lex.monotone_fst _ _ hl
    have hu' : time p.last ≤ z.1-T+b := Prod.Lex.monotone_fst _ _ hu
    refine ⟨⟨hp,rfl,rfl⟩,⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,by linarith,by linarith,hc⟩
    apply le_after
    simp only [NNReal.coe_zero,neg_zero]
    linarith

lemma key_mem (n : Counts) {t : ℝ} {i : Cell.Tag} (hp : p.Uses t i) :
    (i.1,leftLim (n i.1) (-t).toNNReal) ∈ used n p := by
  obtain ⟨d,hd,ht,hi⟩ := hp
  rw [used,List.mem_toFinset,List.mem_filterMap]
  exact ⟨d,hd,by rw [hi,ht]; rfl⟩

lemma controls (ht : z.1+b ≤ T)
    (a : A3.Requirements square v B W m (z.1-T) z.2 b L h (axis n)) :
    Controls T z v b W (m*B) h L n := by
  obtain ⟨⟨p,hp,hl,hu,hc,he⟩,ub,common,loss⟩ := a
  rw [score_eq] at he
  refine ⟨⟨p,(segment_iff ht).mpr ⟨hp,hl,hu,hc⟩,he⟩,?_,?_,?_⟩
  · intro q hq
    rw [← score_eq]
    exact ub q ((segment_iff ht).mp hq)
  · intro q r hq hr eq er hd
    obtain ⟨hq,hq₁,hq₂,hq₃⟩ := (segment_iff ht).mp hq
    obtain ⟨hr,hr₁,hr₂,hr₃⟩ := (segment_iff ht).mp hr
    rw [← score_eq] at eq er
    exact common ⟨q,r,⟨hq,hq₁,hq₂,hq₃,eq⟩,⟨hr,hr₁,hr₂,hr₃,er⟩,fun _ _ h₁ h₂ =>
      Finset.disjoint_left.mp hd (key_mem n h₁) (key_mem n h₂)⟩
  · intro q hq hd
    rw [← score_eq]
    exact loss q ((segment_iff ht).mp hq) (by rwa [History.displacement,Int.cast_sub])

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
