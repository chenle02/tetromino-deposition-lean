/-
Le Chen. P:sh-chord A4b. Retained rows preserve the ramp on bounded films. Book, Chapters 14
and 20. Adapted from Cell/StripReplacementSafe and StripReplacementReplay.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Agreement
public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Trajectory
public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Replay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (optimalPieces recordScore rampTail)
open MarkReplace (readyFilm)

variable {T a l : Time} {ν u r : ℝ} {W K j i : ℕ} {f g : Film}

def bounded (T a l : Time) (u ν r : ℝ) (j i : ℕ) (f : Film) :=
  ∀ x k, optimalPieces (frames f) (flags f) u T l j x k →
    ∀ p ∈ markPositions (frames f) (flags f) T ν a (a+l)
      (x i) (x (i+1)) (k i), |p| ≤ r

lemma replay (hf : readyFilm f) (hg : readyFilm g) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r + 4 < (K:ℝ)*W)
    (hb : bounded T a l u ν r j i f)
    (he : ∀ y t, t ∈ Ioc 0 T → t ∉ outside T a l ν W K y → ∀ z e, y-z ∈ footprint e →
      (fired f z t e ↔ fired g z t e)) :
    recordScore T u (tape f) ≤ recordScore T u (tape g) := by
  obtain ⟨p,hp,hpay⟩ := route_attained (X := tape f) hf.1 hf.2 T u
  obtain ⟨x,k,hopt,hclear⟩ := Retention.pieces hj.symm hp hpay
  specialize hclear i hi ν (outside T a l ν W K)
  have hend : ((i+1:ℕ):Time)*l = a+l := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,ha]
  rw [ha,hend] at hclear
  have h := hclear (fun _ _ h => h.1) fun _ _ h hmem =>
    h.2 ((add_le_add_left (hb x k hopt _ hmem) 4).trans_lt hr)
  have h' := clear_transfer (X := tape f) (Y := tape g) he le_rfl h
  exact hpay.symm.trans_le
    (route_pay_le (X := tape g) hg.1 hg.2 (p := p) (T := T) (clear_to_route h') u)

lemma unchanged (hf : readyFilm f) (hg : readyFilm g) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r + 4 < (K:ℝ)*W)
    (hb : bounded T a l u ν r j i f) (hc : bounded T a l u ν r j i g)
    (he : ∀ y t, t ∈ Ioc 0 T → t ∉ outside T a l ν W K y → ∀ z e, y-z ∈ footprint e →
      (fired f z t e ↔ fired g z t e))
    (b : Bool) (m z q : ℝ) : rampReader T u b m z q f = rampReader T u b m z q g := by
  have h := le_antisymm (replay hf hg hi hj ha hr hb he)
    (replay hg hf hi hj ha hr hc (fun y t ht ho z e hy => (he y t ht ho z e hy).symm))
  rw [rampReader_eq _ _ _ _ _ _ _ hf, rampReader_eq _ _ _ _ _ _ _ hg]
  exact congrArg (rampTail b m z q) h

end TetrominoDeposition.Sh.Link.Marked
