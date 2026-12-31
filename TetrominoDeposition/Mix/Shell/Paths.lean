/-
Le Chen. L:mix-shell, paths of a field and paths of the clocks. On the negative side of the
axis, a path of the field between the layers just before the times -t and -s is a path of the
clocks of the second half over the times (s,t], with the same ends and the same number of
launches. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Regular
import TetrominoDeposition.Shells.PassageAgreement.Closure
import TetrominoDeposition.Ring.DyadicBox.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Time good)
open Cell (RecordZ AxisZ Bits stored storeField fieldOf)
open Shells (History Endpoints)
open Ring.Confined (traceLine)

variable {n : Counts} {b : Bits} {Y : AxisZ} {s t : Time} {p : History} {x y q : ℤ} {V : Set ℤ}

lemma history_trace (hn : good n) (hY : Y.2 = storeField (fieldOf n b)) (hst : s ≤ t)
    (hp : Endpoints Y none (Shells.before (-(t:ℝ))) (Shells.before (-(s:ℝ))) x y p) :
    ∃ V, traceLine n b s (Ioc s t) x y p.reward V := by
  obtain ⟨hp, rfl, rfl⟩ := hp
  have e : Y = (Y.1, storeField (fieldOf n b)) := Prod.ext rfl hY
  rw [e] at hp
  have h : (p.word, p.finish, p.reward) ∈ Graphical.routes n (Cell.marks b) s t p.start := by
    rw [← (Shells.passageAgreement n hn b Y.1 s t hst p.start).1]
    exact ⟨p, hp, rfl, rfl⟩
  exact ⟨_, p.word, h, rfl⟩

lemma trace_history (hn : good n) (hY : Y.2 = storeField (fieldOf n b)) (hst : s ≤ t)
    (h : traceLine n b s (Ioc s t) x y q V) :
    ∃ p, Endpoints Y none (Shells.before (-(t:ℝ))) (Shells.before (-(s:ℝ))) x y p ∧
      p.reward = q := by
  obtain ⟨cs, h, -⟩ := h
  have h' : (cs, y, q) ∈ Graphical.routes n (Cell.marks b) s t x := h
  rw [← (Shells.passageAgreement n hn b Y.1 s t hst x).1] at h'
  obtain ⟨p, hp, hx, he⟩ := h'
  have e : Y = (Y.1, storeField (fieldOf n b)) := Prod.ext rfl hY
  rw [← e] at hp
  simp only [Prod.mk.injEq] at he
  exact ⟨p, ⟨hp, hx, he.2.1.symm⟩, he.2.2.symm⟩

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S} {r f : ℝ}

/-- The dictionary between the ages r ≤ f, for a field whose second half shows the clocks at ω. -/
theorem piece_iff (hn : good (X.N ω)) (hY : Y.2 = stored X.N X.B ω) (hrf : r ≤ f) :
    (∃ p, Endpoints Y none (Shells.before (-(X.physical f:ℝ)))
      (Shells.before (-(X.physical r:ℝ))) x y p ∧ p.reward = q) ↔
      ∃ V, pieceOn X r (Ioc (X.physical r) (X.physical f)) x y q V ω := by
  have hst := physical_mono X hrf
  have key (V : Set ℤ) := (Ring.dyadicBox (X.N ω) (X.B ω) hn.1).1 (X.physical r) (X.physical f)
    x y q V
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨V, h⟩ := history_trace hn hY hst hp
    exact ⟨V, (key V).2 h⟩
  · rintro ⟨V, h⟩
    exact trace_history hn hY hst ((key V).1 h)

end TetrominoDeposition.Mix.Shell
