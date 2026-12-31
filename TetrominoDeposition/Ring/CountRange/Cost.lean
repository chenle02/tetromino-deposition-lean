/-
Le Chen. Appending launches: passages, the excess and the deficit. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.Cut
public import TetrominoDeposition.Ring.Incoming

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.CountRange

open Graphical Passages

variable {L : ℕ} [NeZero L]

/-- Appending launches cannot lower a passage with given endpoints,
since the path can stay. -/
lemma passage_le_append (w u : List (Letter L)) (x y : ZMod L) :
    passage w x y ≤ passage (w ++ u) x y := by
  calc passage w x y = passage w x y + 0 := (add_zero _).symm
    _ ≤ passage w x y + passage u y y := add_le_add le_rfl (passage_stay u y)
    _ ≤ passage (w ++ u) x y := join_bound w u x y y

/-- The positive part of a passage above h, with a missing passage at 0. -/
private lemma excess_term_mono (h : ℝ) {a b : WithBot ℤ} (hab : a ≤ b) :
    WithBot.recBotCoe (motive := fun _ => ℝ) 0 (fun k : ℤ => max ((k:ℝ) - h) 0) a ≤
      WithBot.recBotCoe (motive := fun _ => ℝ) 0 (fun k : ℤ => max ((k:ℝ) - h) 0) b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    induction b using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe k => exact le_max_right _ _
  | coe j =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd hab (by simp)
    | coe k =>
      have : (j:ℝ) ≤ k := by exact_mod_cast WithBot.coe_le_coe.mp hab
      exact max_le_max (by linarith) le_rfl

lemma excess_le_append (w u : List (Letter L)) (h : ℝ) :
    excess w h ≤ excess (w ++ u) h := by
  let f := fun (v : List (Letter L)) (x y : ZMod L) =>
    WithBot.recBotCoe (motive := fun _ => ℝ) 0 (fun k : ℤ => max ((k:ℝ) - h) 0) (passage v y x)
  change peak (fun x => peak (f w x)) ≤ peak (fun x => peak (f (w ++ u) x))
  refine Finset.sup'_le _ _ fun x _ => ?_
  refine (Finset.sup'_le _ _ fun y _ => ?_).trans (le_peak (fun x => peak (f (w ++ u) x)) x)
  exact (excess_term_mono h (passage_le_append w u y x)).trans (le_peak (f (w ++ u) x) y)

lemma deficit_append_le (w u : List (Letter L)) (h : ℝ) :
    deficit (w ++ u) h ≤ deficit w h := by
  let f := fun (v : List (Letter L)) (x : ZMod L) =>
    max (h - (((passage v x x).unbotD 0 : ℤ) : ℝ)) 0
  change peak (f (w ++ u)) ≤ peak (f w)
  refine Finset.sup'_le _ _ fun x _ => (?_ : f (w ++ u) x ≤ f w x).trans (le_peak (f w) x)
  refine max_le_max ?_ le_rfl
  have h0 := passage_stay w x
  have hle := passage_le_append w u x x
  obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot h0)
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (h0.trans hle))
  rw [← hj, ← hk] at hle
  rw [← hj, ← hk]
  simp only [WithBot.unbotD_coe]
  have : (j:ℝ) ≤ k := by exact_mod_cast WithBot.coe_le_coe.mp hle
  linarith

omit [NeZero L] in
/-- The first j letters of a stream. -/
def pre (z : ℕ → Letter L) (j : ℕ) : List (Letter L) := (List.range j).map z

omit [NeZero L] in
lemma pre_add (z : ℕ → Letter L) (j k : ℕ) :
    pre z (j + k) = pre z j ++ (List.range k).map (fun i => z (j + i)) := by
  simp [pre, List.range_add, List.map_append, List.map_map, Function.comp_def]

lemma excess_mono (z : ℕ → Letter L) (h : ℝ) : Monotone fun j => excess (pre z j) h := by
  intro j k hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  simp only [pre_add]
  exact excess_le_append _ _ h

lemma deficit_anti (z : ℕ → Letter L) (h : ℝ) : Antitone fun j => deficit (pre z j) h := by
  intro j k hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  simp only [pre_add]
  exact deficit_append_le _ _ h

end TetrominoDeposition.Ring.CountRange
