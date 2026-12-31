/-
Le Chen. P:sh-chord A4b. Clear routes and exterior replay at marked launches. Book, Chapters
14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitsTarget
public import TetrominoDeposition.Cell.AvoidSpanTests
public import TetrominoDeposition.Cell.FirstWinner

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (clearSpan query_upper recordScore)

variable {F : ℤ → Set Time} {T t : Time} {X Y : Catalogue} {n : Counts} {b : Marks}
  {top : Bool} {x y k : ℤ} {l : List ℤ}

lemma clear_to_route (h : clearRoute F n b top t y l x k) :
    Route n b 0 y (queryTimes top 0 t) l x k := by
  induction l generalizing top t y k with
  | nil =>
    rw [clearRoute] at h
    obtain ⟨rfl,rfl,_,hs⟩ := h
    exact .stop hs
  | cons c l ih =>
    rw [clearRoute] at h
    obtain ⟨r,hr,a,g,hf,hw,hm,hc,_,ht⟩ := h
    have hh := Route.step hr hf hw hm hc (ih ht)
    rwa [show weight g (y-a) c + (k - weight g (y-a) c) = k by omega] at hh

lemma route_clear_empty {w : Set Time} (h : Route n b 0 y w l x k)
    (hw : w = queryTimes top 0 t) :
    clearRoute (fun _ => ∅) n b top t y l x k := by
  induction h generalizing top t with
  | stop hn =>
    rw [hw] at hn
    rw [clearRoute]
    exact ⟨rfl,rfl,fun _ _ => id,hn⟩
  | @step y w r a g c l x k hr hf hit hm hc ht ih =>
    subst w
    rw [clearRoute]
    refine ⟨r,hr,a,g,hf,hit,hm,hc,fun _ _ => id,?_⟩
    rw [add_sub_cancel_left]
    exact ih (top:=false) (t:=r) rfl

/-- Only launches writing the current site on a clear span enter the test. -/
lemma clear_transfer
    (he : ∀ z r, r ∈ Ioc 0 T → r ∉ F z → ∀ a g, z-a ∈ footprint g →
      (fires X.1 X.2 a r g ↔ fires Y.1 Y.2 a r g))
    (ht : t ≤ T) (h : clearRoute F X.1 X.2 top t y l x k) :
    clearRoute F Y.1 Y.2 top t y l x k := by
  induction l generalizing top t y k with
  | nil =>
    rw [clearRoute] at h ⊢
    obtain ⟨hx,hk,hs,hn⟩ := h
    refine ⟨hx,hk,hs,?_⟩
    rintro r hr ⟨a,g,hf,hw⟩
    have hu := query_upper hr
    exact hn r hr ⟨a,g,(he y r ⟨hu.1,hu.2.trans ht⟩ (hs r ⟨bot_le,hu.2⟩) a g hw).mpr hf,hw⟩
  | cons c l ih =>
    rw [clearRoute] at h ⊢
    obtain ⟨r,hr,a,g,hf,hw,hm,hc,hs,hl⟩ := h
    have hu := query_upper hr
    have hf' := (he y r ⟨hu.1,hu.2.trans ht⟩ (hs r ⟨le_rfl,hu.2⟩) a g hw).mp hf
    refine ⟨r,hr,a,g,hf',hw,?_,hc,hs,ih (hu.2.trans ht) hl⟩
    rintro s hs' ⟨a',g',hf'',hw'⟩
    by_contra! hlt
    have hu' := query_upper hs'
    have eq := he y s ⟨hu'.1,hu'.2.trans ht⟩ (hs s ⟨hlt.le,hu'.2⟩) a' g' hw'
    exact hlt.not_ge (hm s hs' ⟨a',g',eq.mpr hf'',hw'⟩)

/-- Each route earns at most the best tilted score at site zero. -/
lemma route_pay_le (hx : good X.1) (hd : exactDepth X.1) {p : List ℤ × ℤ × ℤ}
    (hp : p ∈ routes X.1 X.2 0 T 0) (u : ℝ) :
    pay .output u p.2 ≤ recordScore T u X := by
  have hq : p.2.2 ∈ weightsAt X.1 X.2 0 T p.2.1 0 := ⟨p.1,hp⟩
  have hi := best_weight hx (show (0:Time) ≤ T from bot_le) hq
  obtain ⟨k,hk,_⟩ := optimal_weight hx (show (0:Time) ≤ T from bot_le)
    (ne_bot_of_gt ((WithBot.bot_lt_coe p.2.2).trans_le hi))
  rw [hk,WithBot.coe_le_coe] at hi
  have hc : (p.2.1,k) ∈ choices X.1 X.2 0 (initialWindow T) .output := by
    simpa only [choices,mem_ofPred_eq,initialWindow,EndFixed.start,EndFixed.finish,zero_add] using hk
  refine le_trans ?_ ((score_is_max (u:=u) hx hd).2 (mem_image_of_mem _ hc))
  exact add_le_add_left (show (p.2.2:ℝ) ≤ k by exact_mod_cast hi) _

lemma route_attained (hx : good X.1) (hd : exactDepth X.1) (T : Time) (u : ℝ) :
    ∃ p ∈ routes X.1 X.2 0 T 0, pay .output u p.2 = recordScore T u X := by
  obtain ⟨⟨i,k⟩,hc,hp⟩ :=
    (score_is_max (b:=X.2) (w:=initialWindow T) (z:=0) (side:=.output) (u:=u) hx hd).1
  have he : passage X.1 X.2 0 T i 0 = ↑k := by
    simpa only [choices,mem_ofPred_eq,initialWindow,EndFixed.start,EndFixed.finish,zero_add] using hc
  obtain ⟨l,hl⟩ := ((passage_coe hx (show (0:Time) ≤ T from bot_le)).mp he).1
  exact ⟨(l,i,k),hl,hp⟩

end TetrominoDeposition.Sh.Link.Marked
