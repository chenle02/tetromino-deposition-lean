/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.OfferSources
public import TetrominoDeposition.Cell.UnitScores

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Y V : Pair} {Z : Board} {p : Race} {h : Profile ℝ}
  {i j k y : ℤ} {e : Bool} {x r s a δ : ℝ} {w : List Launch}

/-- One source wins strictly at each of the two different origins. -/
def origins (Y : Pair) (l r : ℤ) (s δ : ℝ) : Prop :=
  Y.left r < Y.left l ∧ Y.right l < Y.right r ∧
  Y.left l = (s:Value) ∧ Y.right r = ((s+δ:ℝ):Value)

lemma origin_values {l r : ℤ} (hl : Y.left r < Y.left l) (hr : Y.right l < Y.right r)
    (he : Y.left l + (h j : Value) = (x:Value))
    (hf : Y.right r + (h j : Value) = ((x+δ:ℝ):Value)) :
    ∃ s, x = s+h j ∧ origins Y l r s δ := by
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (bot_le.trans_lt hl))
  obtain ⟨t,ht⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (bot_le.trans_lt hr))
  rw [← hs,← WithBot.coe_add,WithBot.coe_inj] at he
  rw [← ht,← WithBot.coe_add,WithBot.coe_inj] at hf
  refine ⟨s,he.symm,hl,hr,hs.symm,?_⟩
  rw [← ht,WithBot.coe_inj]
  linarith

lemma two_origins (hm : j = i-1 ∨ j = i+1)
    (hl : evaluates Y.left (readRow (i,true) h) x)
    (hr : evaluates Y.right (readRow (i,true) h) (x+δ))
    (hp : ¬ shared Y (readRow (i,true) h) x (x+δ))
    (hg : sharedAt (act Y i true) h x (x+δ) j) :
    ∃ s, x = s+h j ∧ (origins Y i j s δ ∨ origins Y j i s δ) := by
  have h₁ := not_both_wait hm hp hg
  have h₂ := not_both_jump hm hl hr hp hg
  simp only [sharedAt,act,at_neighbor _ hm] at hg
  rcases lt_or_ge (Y.left j) (Y.left i) with ht|ht
  · have hu : Y.right i < Y.right j := lt_of_not_ge fun h => h₂ ⟨ht.le,h⟩
    rw [max_eq_right ht.le,max_eq_left hu.le] at hg
    obtain ⟨s,he,ho⟩ := origin_values (h:=h) (j:=j) ht hu hg.1 hg.2
    exact ⟨s,he,Or.inl ho⟩
  · have hu : Y.right j < Y.right i := lt_of_not_ge fun h => h₁ ⟨ht,h⟩
    have hv : Y.left i < Y.left j := lt_of_not_ge fun h => h₂ ⟨h,hu.le⟩
    rw [max_eq_left hv.le,max_eq_right hu.le] at hg
    obtain ⟨s,he,ho⟩ := origin_values (h:=h) (j:=j) hv hu hg.1 hg.2
    exact ⟨s,he,Or.inr ho⟩

end Competition

end TetrominoDeposition.Cell
