/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidSpanTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

/-- Replace quantified times by countably many arrival tests. -/
def avoidIndex (F : ℤ → Set Time) (n : Counts) (b : Bits) (T : Time) :
    Bool → Time → ℤ → List ℤ → Prop
  | top,t,y,[] => clearSpan F y 0 t ∧ ∀ i, ¬ atIndex n T (queryTimes top 0 t) y i
  | top,t,y,c::l => ∃ i, atIndex n T (queryTimes top 0 t) y i ∧
      (∀ j, atIndex n T (queryTimes top 0 t) y j → arrival n y T j ≤ arrival n y T i) ∧
      c ∈ readers (cell (b (y,i))) ∧ clearSpan F y (arrival n y T i) t ∧
      avoidIndex F n b T false (arrival n y T i) (y+c) l

lemma avoid_index_iff (hn : regular n) (ht : t ≤ T) :
    avoidIndex F n b T top t y l ↔ avoids F n b top t y l := by
  induction l generalizing top t y with
  | nil =>
    simp only [avoidIndex,avoids]
    apply and_congr_right
    intro _
    constructor
    · intro h r hr hring
      obtain ⟨hi,he⟩ := arrival_of_ring hn hring ((query_upper hr).2.trans ht)
      exact h _ ⟨hi,he.symm ▸ hr⟩
    exact fun h i hi => h _ hi.2 (arrival_spec hn hi.1).1
  | cons c l ih =>
    rw [avoidIndex,avoids]
    constructor
    · rintro ⟨i,hi,hmax,hc,hs,hl⟩
      obtain ⟨hr,he⟩ := arrival_spec hn hi.1
      refine ⟨_,hi.2,hr,?_,by rw [he]; exact hc,hs,
        (ih ((query_upper hi.2).2.trans ht)).mp hl⟩
      intro r h hring
      obtain ⟨hj,hj'⟩ := arrival_of_ring hn hring ((query_upper h).2.trans ht)
      exact hj'.ge.trans (hmax _ ⟨hj,hj'.symm ▸ h⟩)
    rintro ⟨r,hr,hring,hmax,hc,hs,hl⟩
    have hrt := (query_upper hr).2.trans ht
    obtain ⟨hi,he⟩ := arrival_of_ring hn hring hrt
    refine ⟨_,⟨hi,he.symm ▸ hr⟩,fun j hj =>
      (hmax _ hj.2 (arrival_spec hn hj.1).1).trans_eq he.symm,hc,?_⟩
    rw [he]
    exact ⟨hs,(ih hrt).mpr hl⟩

end Chord

end TetrominoDeposition.Cell
