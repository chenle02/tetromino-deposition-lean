/- Le Chen. A4. Reproduce the spatial trace of each old path. Fill all missing stays on a padded interval, then cut back to the specified faces. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Launch
public import TetrominoDeposition.Shells.Interior.CertFill
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {a b : Layer} {p : History}

lemma replay (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (hp : path n a b p) (hb : b ≤ post 0) :
    ∃ q, path m a b q ∧ Trace a b p q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      pay p ≤ pay q := by
  have hab := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  have hs : Span a b := ⟨hp.2.1 ▸ hp.1.1,hp.2.2 ▸ hp.1.2.1,hab,hb⟩
  let w : History := ⟨before (time a-1),after (time b+1),p.start,p.steps⟩
  have hw : Interior.Loose (axis m) (time a-1) (time b+1) w := by
    refine ⟨rfl,rfl,hp.1.2.2.2.1,fun d hd => ?_⟩
    obtain ⟨t,ht,hu,hr,he,hz⟩ := step_info hn hs hp hd
    have ht' : time a ≤ -(t : ℝ) := Prod.Lex.monotone_fst _ _ ht
    have hu' : -(t : ℝ) ≤ time b := Prod.Lex.monotone_fst _ _ hu
    rw [he]
    refine ⟨(hp.1.2.2.2.2.1 d hd).1,rfl,?_,_,hz,rfl,?_⟩
    · change -(t : ℝ) ∈ Icc (time a-1) (time b+1)
      exact ⟨by linarith,by linarith⟩
    · exact (launch_pre hm _ _ _).mpr ⟨keep _ _ hr,rfl⟩
  have htime : time a ≤ time b := Prod.Lex.monotone_fst _ _ hab
  obtain ⟨q,hq,_,he,_⟩ := hw.fill (axis_regular hm) (by linarith)
  have hqa : q.first ≤ a := hq.2.1.trans_le (Prod.Lex.toLex_le_toLex.mpr
    (.inl (show time a-1 < time a by linarith)))
  have hqb : b ≤ q.last := le_trans (b := after (time b+1)) (Prod.Lex.toLex_le_toLex.mpr
    (.inl (show time b < time b+1 by linarith))) hq.2.2.ge
  obtain ⟨hr,he'⟩ := (cutting (axis m)).1 _ none hq.1 _ _ hs.1 hs.2.1 ⟨hqa,hab,hqb⟩
  have ht : Trace a b p (q.restrict a b) := fun c _ hc =>
    (he' c hc).trans (congrFun he c)
  refine ⟨_,hr,ht,?_,?_,pay_mono hn hm keep hs hp hr ht⟩
  · rw [← site_initial hr.1,← site_initial hp.1,hr.2.1,hp.2.1]
    exact ht _ hs.1 ⟨le_rfl,hab⟩
  · rw [History.finish,History.finish,hp.2.2]
    exact ht _ hs.2.1 ⟨hab,le_rfl⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
