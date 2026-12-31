/-
Le Chen. T4 of the short route, eleventh part: the increments along the top row. In the
stationary model they are independent with the law of the bottom edges; read from the right
end they start the walk that is compared with the exit along the bottom.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Flip
public import TetrominoDeposition.Goe.GeoTail.Walk
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The increment of the height over the column k in the top row. -/
def top (x : Slot m n → ℕ) (k : ℕ) : ℕ := sweep (n + 1) (flip x) (left k)

lemma top_sum (x : Slot m n → ℕ) (p : ℕ) (hp : p ≤ m + 1) : height x p (n + 1) =
    ∑ k ∈ Finset.range (n + 1), flip x (bot k) + ∑ k ∈ Finset.range p, top x k := by
  rw [← height_flip, height_eq (flip x) (n + 1) p le_rfl hp]
  rfl

/-- The heights in the top row, from the right end. -/
theorem last_sum (x : Slot m n → ℕ) (k : ℕ) (hk : k ≤ m + 1) : height x (m + 1) (n + 1) =
    height x (m + 1 - k) (n + 1) + ∑ i ∈ Finset.range k, top x (m - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), Finset.sum_range_succ, top_sum x _ (Nat.sub_le _ _),
      top_sum x _ (Nat.sub_le _ _), show m + 1 - k = (m - k) + 1 by omega,
      show m + 1 - (k + 1) = m - k by omega, Finset.sum_range_succ (top x) (m - k)]
    ring

/-- **The law of the top row**, read from the right end, in the stationary model. -/
theorem top_law {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    (model m n a b (a * b)).map (fun x (k : Fin (m + 1)) => top x (m - k)) =
      Measure.pi fun _ => geo a := by
  have s0 : 0 < a * b := mul_pos ha.1 hb.1
  have s1 : a * b < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have rp (l : Slot n m) : 0 ≤ ratio b a (a * b) l ∧ ratio b a (a * b) l < 1 := by
    rcases l with l | l | l
    exacts [⟨hb.1.le, hb.2⟩, ⟨ha.1.le, ha.2⟩, ⟨s0.le, s1⟩]
  have pr (l : Slot n m) : IsProbabilityMeasure (geo (ratio b a (a * b) l)) :=
    geo_prob (rp l).1 (rp l).2
  have : IsProbabilityMeasure (model n m b a (a * b)) := by unfold model; infer_instance
  have sp : MeasurePreserving (sweep (n + 1)) (model n m b a (a * b)) (model n m b a (a * b)) :=
    sweep_preserving (m := n) (n := m) (fun l => geo (ratio b a (a * b) l))
      (fun l => 1 - ratio b a (a * b) l) (ratio b a (a * b)) (fun l => by linarith [(rp l).2])
      (fun l => (rp l).1) (fun l k => geo_singleton _ k)
      (fun i j => by simp [ratio, bot, left, cell, mul_comm]) (n + 1)
  have ind : iIndepFun (fun (l : Slot n m) (x : Slot n m → ℕ) => x l) (model n m b a (a * b)) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have inj : Function.Injective fun k : Fin (m + 1) => (left (m - k) : Slot n m) := by
    intro i j h
    have h' : Fin.ofNat (m + 1) (m - i) = Fin.ofNat (m + 1) (m - j) := by simpa [left] using h
    have := (ofNat_inj (Nat.sub_le _ _) (Nat.sub_le _ _)).1 h'
    have := i.is_lt
    have := j.is_lt
    exact Fin.ext (by omega)
  have row : (model n m b a (a * b)).map (fun x (k : Fin (m + 1)) => x (left (m - k))) =
      Measure.pi fun _ => geo a :=
    map_eq_pi (Y := fun (k : Fin (m + 1)) (x : Slot n m → ℕ) => x (left (m - k)))
      (ind.precomp inj) fun k =>
        (measurePreserving_eval (fun l => geo (ratio b a (a * b) l)) (left (m - k))).hasLaw
  have mr : Measurable fun (x : Slot n m → ℕ) (k : Fin (m + 1)) => x (left (m - k)) :=
    measurable_of_countable _
  have mf : Measurable (flip : (Slot m n → ℕ) → Slot n m → ℕ) := measurable_of_countable _
  rw [← row]
  conv_rhs => rw [← sp.map_eq, ← flip_law (m := m) (n := n) ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩
    ⟨s0.le, s1⟩]
  rw [Measure.map_map sp.measurable mf, Measure.map_map mr (sp.measurable.comp mf)]
  rfl

end TetrominoDeposition.Goe.GeoTail
