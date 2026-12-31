/-
Le Chen. P:sh-chord A4b. Countable tests for launch sites and marks on a clear route. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Replay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (clearSpan query_upper)

variable {F : ℤ → Set Time} {T t : Time} {X : Catalogue}
  {top : Bool} {x y k a : ℤ} {i : ℕ} {g : Mark} {l : List ℤ}

/-- The index refers to the clock at the anchor. The covered site can
differ from that anchor. -/
def hitIndex (X : Catalogue) (T : Time) (top : Bool) (t : Time)
    (y a : ℤ) (i : ℕ) (g : Mark) : Prop :=
  atIndex X.1 T (queryTimes top 0 t) a i ∧ X.2 (a,i) = g ∧ y-a ∈ footprint g

lemma hit_sound (hn : regular X.1) (h : hitIndex X T top t y a i g) :
    let r := arrival X.1 a T i
    r ∈ queryTimes top 0 t ∧ fires X.1 X.2 a r g ∧ y-a ∈ footprint g := by
  obtain ⟨hr,he⟩ := arrival_spec hn h.1.1
  exact ⟨h.1.2,⟨hr,by rw [he]; exact h.2.1⟩,h.2.2⟩

lemma hit_complete (hn : regular X.1) (ht : t ≤ T) {r : Time}
    (hr : r ∈ queryTimes top 0 t) (hf : fires X.1 X.2 a r g) (hw : y-a ∈ footprint g) :
    ∃ i, hitIndex X T top t y a i g ∧ arrival X.1 a T i = r := by
  obtain ⟨i,hi,he,hg⟩ := (fires_iff_index hn X.2 ((query_upper hr).2.trans ht) g).mp hf
  exact ⟨i,⟨⟨hi,he.symm ▸ hr⟩,hg,hw⟩,he⟩

/-- Each test quantifies over anchors, arrival indices and marks.
At a jump, the recursive call retains the same time as its closed upper
endpoint for the span test, and excludes it from the next launch query. -/
def indexedClear (F : ℤ → Set Time) (X : Catalogue) (T : Time) :
    Bool → Time → ℤ → List ℤ → ℤ → ℤ → Prop
  | top,t,y,[],x,k => x = y ∧ k = 0 ∧ clearSpan F y 0 t ∧
      ∀ a i g, ¬ hitIndex X T top t y a i g
  | top,t,y,c::l,x,k => ∃ a i g, hitIndex X T top t y a i g ∧
      (∀ e j b, hitIndex X T top t y e j b → arrival X.1 e T j ≤ arrival X.1 a T i) ∧
      c ∈ readers g ∧ clearSpan F y (arrival X.1 a T i) t ∧
      indexedClear F X T false (arrival X.1 a T i) (a+c) l x (k - weight g (y-a) c)

lemma indexed_clear_iff (hn : regular X.1) (ht : t ≤ T) :
    indexedClear F X T top t y l x k ↔ clearRoute F X.1 X.2 top t y l x k := by
  induction l generalizing top t y k with
  | nil =>
    rw [indexedClear,clearRoute]
    constructor
    · rintro ⟨hx,hk,hs,hnone⟩
      refine ⟨hx,hk,hs,?_⟩
      rintro r hr ⟨a,g,hf,hw⟩
      obtain ⟨i,hi,_⟩ := hit_complete hn ht hr hf hw
      exact hnone a i g hi
    rintro ⟨hx,hk,hs,hnone⟩
    refine ⟨hx,hk,hs,fun a i g hi => ?_⟩
    obtain ⟨hr,hf,hw⟩ := hit_sound hn hi
    exact hnone _ hr ⟨a,g,hf,hw⟩
  | cons c l ih =>
    rw [indexedClear,clearRoute]
    constructor
    · rintro ⟨a,i,g,hi,hm,hc,hs,hl⟩
      obtain ⟨hr,hf,hw⟩ := hit_sound hn hi
      refine ⟨_,hr,a,g,hf,hw,?_,hc,hs,(ih ((query_upper hr).2.trans ht)).mp hl⟩
      rintro s hq ⟨e,b,hb,he⟩
      obtain ⟨j,hj,eq⟩ := hit_complete hn ht hq hb he
      exact eq.ge.trans (hm e j b hj)
    rintro ⟨r,hr,a,g,hf,hw,hm,hc,hs,hl⟩
    obtain ⟨i,hi,he⟩ := hit_complete hn ht hr hf hw
    refine ⟨a,i,g,hi,?_,hc,?_⟩
    · intro e j b hj
      obtain ⟨hq,hb,hw'⟩ := hit_sound hn hj
      exact (hm _ hq ⟨e,b,hb,hw'⟩).trans_eq he.symm
    rw [he]
    exact ⟨hs,(ih ((query_upper hr).2.trans ht)).mpr hl⟩

end TetrominoDeposition.Sh.Link.Marked
