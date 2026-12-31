/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Composition of two real passages, including
no-path sentinels. Book, Chapter 20. Adapted from Sh/Scales/PairGlue.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairLaw

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

def entry (X : AnchorField) (r : Time) (x : ℤ) := (X 0 (initialWindow r)).1 x

lemma entry_best {n : Counts} (hn : good n) {x : ℤ}
    (he : best (3/4) n full 0 r x 0 ≠ ⊥) :
    0 ≤ entry (anchorField (3/4) n) r x ∧
      best (3/4) n full 0 r x 0 = ↑(entry (anchorField (3/4) n) r x) := by
  obtain ⟨q,hq,d,_,rfl⟩ := optimal hn (show (0:Time) ≤ r from bot_le) he
  have hp := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg (α := ℝ) d.length)).trans
    (reward_bounds (by constructor <;> norm_num) d).1
  simp [entry,anchorField,pairValue,initialWindow,hq,hp]

lemma glue {n : Counts} (hn : good n)
    (he : (later s (anchorField (3/4) n), past s (anchorField (3/4) n)) ∈ joined s r σ a b) :
    anchorField (3/4) n ∈ reach (s+r) σ a b := by
  obtain ⟨x,i,hq,hi,hp⟩ := he
  let q := entry (later s (anchorField (3/4) n)) r x
  have h₁ : ((b-q : ℝ) : WithBot ℝ) ≤ best (3/4) n full 0 s (x+i) x := by
    refine (hit_zero hn _ _ _ _).mp ?_
    unfold hit
    simp only [mem_ofPred_eq,add_sub_cancel_left]
    exact hp
  have h₂ : (q : WithBot ℝ) ≤ best (3/4) n full s (s+r) x 0 := by
    refine (hit_iff hn _ _ _ _ _).mp ?_
    change 0 ≤ q at hq
    simp only [hit,mem_ofPred_eq,sub_zero,max_eq_right hq]; exact le_rfl
  refine ⟨x+i,by rw [Int.cast_add,mul_add]; exact hi,(hit_zero hn _ _ _ _).mpr ?_⟩
  have hu := (add_le_add h₁ h₂).trans (join_le hn bot_le (le_add_of_nonneg_right bot_le))
  simpa only [← WithBot.coe_add,sub_add_cancel] using hu

lemma joint_lift {X Y : AnchorField} {x : ℤ} (hq : 0 ≤ entry X r x)
    (he : shift x Y ∈ reach s σ (a - σ*x) (b - entry X r x)) :
    (X,past s Y) ∈ joined s r σ a b := by
  obtain ⟨i,hi,h⟩ := he
  exact ⟨x,i,hq,by linarith only [hi],by simpa [hit,shift,entry,Path.past] using h⟩

end TetrominoDeposition.Sh.UprightScales.Compare
