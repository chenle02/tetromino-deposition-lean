/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts the slab transport of Sh.UprightMeet.Window
for upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Resample
public import TetrominoDeposition.Sh.UprightMeet.Window

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Selected hiding Chosen Observed Avoiding Exposure Draw
open Cell (AxisZ)
open Diameter (slab)

open PanelShift
open Meet (translate_on translate_pay)

universe u

lemma scored_carry {p : History} {f : Price} {s : ℝ} (t : ℝ) (h : scored f p s) :
    scored f (carry t p) s := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨x,?_,by rw [translate_pay]⟩
  have he : (carry t p).finish = p.finish := carry_site t p p.last
  rw [he]
  exact hx

lemma axis_chosen {n : Graphical.Counts} {X : AxisZ} {T : ℝ}
    (h : Meet.Matches T X n) {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}
    {right : Bool} {p : History}
    (hp : extreme n (before (-T)) (after 0) (Free site r) right p) :
    Chosen T site r right X (carry T p) := by
  have hs : totals n (before (-T)) (after 0) (Free site r) =
      {s | ∃ q, slab 0 T X q ∧ scored (Free site r) q s} := by
    ext s
    exact ⟨fun ⟨q,hq,he⟩ => ⟨_,h.outside hq,scored_carry _ he⟩,
      fun ⟨q,hq,he⟩ => ⟨_,h.inside hq,scored_carry _ he⟩⟩
  obtain ⟨ha,s,M,hsc,hM,hl⟩ := hp.1
  refine ⟨⟨h.outside ha,s,M,scored_carry _ hsc,hs ▸ hM,hl⟩,?_⟩
  rintro q ⟨hq,b,z,hb,hz,hu⟩ c hc
  have hx := translate_on (-T) hc
  have he : p.On none (slide (-T) c) := by
    refine ⟨hx.1, (slide_le (r := T)).mp ?_, (slide_le (r := T)).mp ?_⟩
    · rw [slide_undo]
      exact hc.2.1
    · rw [slide_undo]
      exact hc.2.2
  have hw := hp.2 _ ⟨h.inside hq,b,z,scored_carry _ hb,hs.symm ▸ hz,hu⟩ _ he
  have heq := carry_site T p (slide (-T) c)
  rw [slide_undo] at heq
  rw [heq]
  rwa [carry_site] at hw

theorem winners (paths : UprightPaths.{u}) : Winners.{u} := by
  intro Ω _ P _ N hN f Q
  refine ⟨?_, exposure (Meet.edge_clocks hN) (fun X _ => CuttingPlanarity.cutting X)⟩
  intro T hT m hm site r
  obtain ⟨M,_,h⟩ := Meet.slab_sample paths T hN
  filter_upwards [h] with w hw
  intro right
  let A : Tickets m := (fun i => (site i,0), r)
  obtain ⟨p,hp⟩ := (paths.extremes _ hw.1 _ _ (Meet.whole hT).1 right m A hm).1
  exact ⟨_,axis_chosen hw.2 hp⟩

end TetrominoDeposition.Sh.Upright.Trace
