/-
Le Chen. Compare profiles at a distant multiple of the base dyadic site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram.GapRow

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}
  {cap ε t M u : ℝ} {n k : ℕ} {i : ℤ} {z : Profile ℝ × Ω} (Y : X.GapRow ν cap)

lemma time_scale (he : 0 < ε) (M u : ℝ) :
    ∃ k : ℕ, 1 ≤ (k:ℝ) ∧ 2*M+2*u ≤ ε*((k:ℝ)/2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2*(2*M+2*u)/ε))
  have hh := (div_le_iff₀' he).mp ((le_max_right _ _).trans hk.le)
  exact ⟨k,(le_max_left _ _).trans hk.le,by linarith only [hh]⟩

lemma time_test (hB : 0 < Y.B n) (he : 0 < ε) (hk : 1 ≤ (k:ℝ))
    (hs : 2*M+2*u ≤ ε*((k:ℝ)/2)) (hi : (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n)
    (hz : z.1 0 = 0)
    (hc : |X.current t i z| ≤ M*Y.B n) (hc' : |X.current t 0 z| ≤ M*Y.B n)
    (hp : |Y.dev n (repin (X.evolve t z.1 z.2)) i| ≤ u*Y.B n)
    (hq : |Y.dev n z.1 i| ≤ u*Y.B n) :
    |Y.S n (repin (X.evolve t z.1 z.2)) - Y.S n z.1| ≤ ε := by
  let P := repin (X.evolve t z.1 z.2)
  have ha : 0 < (i:ℝ)*Y.H n :=
    (mul_pos (half_pos (zero_lt_one.trans_le hk)) hB).trans_le hi
  have hid : (Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n) =
      (X.current t i z - X.current t 0 z) - (Y.dev n P i - Y.dev n z.1 i) := by
    unfold dev affine current
    rw [hz]
    change _ = _ - (X.evolve t z.1 z.2 i - X.evolve t z.1 z.2 0 -
      Y.S n P * i * Y.H n - _)
    ring
  have hh : |(Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n)| ≤ ε*((i:ℝ)*Y.H n) := by
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hc hc'))
      ((abs_sub _ _).trans (add_le_add hp hq))).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi he.le)
    linarith only [mul_le_mul_of_nonneg_right hs hB.le]
  rw [abs_mul,abs_of_pos ha] at hh
  exact le_of_mul_le_mul_right hh ha

end TetrominoDeposition.Ages.Diagram.GapRow
