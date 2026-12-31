/-
Le Chen. Duplication preserves both endpoints, the reward and every visited lift. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Walk

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {L : ℕ} [NeZero L]

lemma trace_pair (hL : 3 ≤ L) (w : List (Letter L)) (i : ZMod L) (e : Bool)
    (ih : ∀ x y q V, traceRing (doubled w) x y q V ↔ traceRing w x y q V)
    (x y q : ℤ) (V : Set ℤ) :
    traceRing (doubled (w ++ [(i,Cell.cell e)])) x y q V ↔
      traceRing (w ++ [(i,Cell.cell e)]) x y q V := by
  rw [doubled_last]
  by_cases hi : i = (x : ZMod L)
  · rw [trace_hit hi]
    rcases lower_of_hit hi with hl|hu
    · have hu : twin (lower i) ≠ (x : ZMod (2*L)) := hl ▸ twin_ne (lower i)
      rw [trace_skip hu, trace_hit hl]
      simp only [ih]
    · rw [trace_hit hu]
      apply exists_congr
      intro c
      apply and_congr_right
      intro hc
      simp only [trace_skip (miss_after_upper hL hu e hc),ih]
  · have hh := mt (hit_of_lower (i:=i) (x:=x)) hi
    rw [trace_skip (not_or.mp hh).2, trace_skip (not_or.mp hh).1,
      trace_skip hi, ih]

lemma trace_doubled (hL : 3 ≤ L) (w : List (Letter L))
    (hw : ∀ a ∈ w, isCell a.2) :
    ∀ x y q V, traceRing (doubled w) x y q V ↔ traceRing w x y q V := by
  induction w using List.reverseRecOn with
  | nil => simp only [doubled,List.flatMap_nil,trace_nil,iff_self,implies_true]
  | append_singleton w a ih =>
    rcases a with ⟨i,g⟩
    obtain ⟨e,rfl⟩ := show isCell g from hw (i,g) (by simp)
    exact trace_pair hL w i e (ih fun a ha => hw a (by simp [ha]))

end TetrominoDeposition.Ring.Confined
