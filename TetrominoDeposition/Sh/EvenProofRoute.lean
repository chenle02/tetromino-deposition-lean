/-
T:sh-order. Spatial reflection for a fixed symmetric mark of width d+1. Book, Chapters 4 and
20. Adapted from Cell/ReflectStep.lean, ReflectRoute.lean and ReflectScore.lean, replacing the
one-cell anchor and reader maps.
-/
module

public import TetrominoDeposition.Sh.EvenTarget
import TetrominoDeposition.Cell.ReflectScore

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.Reflection
open Graphical Cell

/-- Reflection sends both local offsets j and c to d minus that offset.
The catalogue only needs these tests on actual hits and readers. -/
structure Symmetric (g : Mark) (d : ℤ) : Prop where
  hit : ∀ j ∈ footprint g, d - j ∈ footprint g
  read : ∀ c ∈ readers g, d - c ∈ readers g
  same : ∀ j ∈ footprint g, ∀ c ∈ readers g, weight g (d - j) (d - c) = weight g j c

lemma square : Symmetric (10, false) 1 := by
  constructor <;> decide

lemma bar : Symmetric (1, true) 0 := by
  constructor <;> decide

/-- A launch covering offsets 0 through d has its left end at -a-d
after reflection about the origin. -/
def anchor (d a : ℤ) : ℤ := -a - d

lemma twice (d a : ℤ) : anchor d (anchor d a) = a := by
  unfold anchor
  omega

def turn (d : ℤ) (n : Counts) : Counts := fun a => n (anchor d a)

lemma turn_twice (d : ℤ) (n : Counts) : turn d (turn d n) = n := by
  funext a
  simp only [turn, twice]

variable {g : Mark} {d a x y q : ℤ} {s t : Time} {n : Counts}
  {w : Set Time} {cs : List ℤ}

lemma fire (g : Mark) (d : ℤ) (h : ring n a t) :
    fires (turn d n) (fun _ => g) (anchor d a) t g := by
  exact ⟨by simpa only [ring, turn, twice] using h, rfl⟩

lemma offset (d y a : ℤ) : -y - anchor d a = d - (y - a) := by
  unfold anchor
  omega

lemma cover_image (h : Symmetric g d) (hc : cover n (fun _ => g) y t) :
    cover (turn d n) (fun _ => g) (-y) t := by
  obtain ⟨a, b, ⟨hr, hb⟩, hit⟩ := hc
  change g = b at hb
  subst b
  refine ⟨anchor d a, g, fire g d hr, ?_⟩
  rw [offset]
  exact h.hit _ hit

lemma cover_back (h : Symmetric g d) (hc : cover (turn d n) (fun _ => g) (-y) t) :
    cover n (fun _ => g) y t := by
  simpa only [turn_twice, neg_neg] using cover_image h hc

/-- The time windows are unchanged, including the open right endpoint
for the tail. A stay also consumes the last launch. -/
lemma route (h : Symmetric g d) (p : Route n (fun _ => g) s y w cs x q) :
    Route (turn d n) (fun _ => g) s (-y) w (cs.map (fun c => d - c)) (-x) q := by
  induction p with
  | stop no => exact .stop fun u hu e => no u hu (cover_back h e)
  | @step y w u a b c rest x k hu hf hit last read _ ih =>
    have hb : g = b := hf.2
    subst b
    have hit' : -y - anchor d a ∈ footprint g := by
      rw [offset]
      exact h.hit _ hit
    have last' : ∀ v ∈ w, cover (turn d n) (fun _ => g) (-y) v → v ≤ u :=
      fun v hv he => last v hv (cover_back h he)
    have tail : Route (turn d n) (fun _ => g) s (anchor d a + (d - c))
        (Ioo s u) (rest.map (fun j => d - j)) (-x) k := by
      rw [show anchor d a + (d - c) = -(a+c) by unfold anchor; omega]
      exact ih
    have step := Route.step hu (fire g d hf.1) hit' last' (h.read _ read) tail
    simpa only [List.map_cons, offset, h.same _ hit _ read] using step

lemma passage_eq (h : Symmetric g d) (n : Counts) (s t : Time) (x y : ℤ) :
    passage (turn d n) (fun _ => g) s t x y =
      passage n (fun _ => g) s t (-x) (-y) := by
  have eq : weightsAt (turn d n) (fun _ => g) s t x y =
      weightsAt n (fun _ => g) s t (-x) (-y) := by
    ext q
    constructor
    · rintro ⟨cs, p⟩
      exact ⟨_, by simpa only [turn_twice] using route h p⟩
    · rintro ⟨cs, p⟩
      exact ⟨_, by simpa only [neg_neg] using route h p⟩
  unfold passage
  rw [eq]

/-- The fixed output zero is unchanged. Each possible input changes sign
and retains its optimal weight, including in the presence of ties. -/
lemma score_eq (h : Symmetric g d) (n : Counts) (v : Window) (u : ℝ) :
    lineScore (turn d n) (fun _ => g) 0 v .output u =
      lineScore n (fun _ => g) 0 v .output (-u) := by
  have pick (i q : ℤ) : (i, q) ∈ choices (turn d n) (fun _ => g) 0 v .output ↔
      (-i, q) ∈ choices n (fun _ => g) 0 v .output := by
    simp [choices, passage_eq h, EndFixed.start, EndFixed.finish]
  unfold lineScore
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨i, q⟩, hi, rfl⟩
    exact ⟨(-i, q), (pick i q).mp hi, (reflect_pay _ _ _ _).symm⟩
  · rintro ⟨⟨i, q⟩, hi, rfl⟩
    refine ⟨(-i, q), (pick (-i) q).mpr (by simpa only [neg_neg]), ?_⟩
    simpa only [neg_neg] using reflect_pay .output u (-i) q

end TetrominoDeposition.Sh.Reflection
