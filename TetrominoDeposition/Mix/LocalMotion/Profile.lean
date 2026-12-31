/-
Le Chen. Motion test: the oscillation of the earlier profile, from the
plain spatial bound. Book, Chapter 19. One application of the bound at the distance m = ⌊C₀ r⌋
covers all sites at once, with b = ε/(2 C₀) and excess ε r / 2.
-/
module

public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Time)
open Ages (Diagram)

universe v

theorem profile_tail (hs : UniformSpatialPlain.{v}) : ∃ C c p : ℝ, 0 < C ∧ 0 < c ∧ 0 < p ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : Time) (r ε : ℝ), 1 ≤ r → 0 < ε →
      ε ≤ 1 → ∀ y : ℤ,
        X.law.real {ω | ∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
          ε * r < |X.score 0 (s : ℝ) 0 z ω - X.score 0 (s : ℝ) 0 y ω|} ≤
          C * Real.exp (-(c * ε ^ (p + 1) * r)) := by
  obtain ⟨C, c, p, hC, hc, hp, h⟩ := hs
  refine ⟨C, c * (1 / 48) ^ p / 2, p, hC, by positivity, hp, ?_⟩
  intro S _ X s r ε hr hε hε1 y
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let m := ⌊24 * r⌋₊
  have hm : (m : ℝ) ≤ 24 * r := Nat.floor_le (by positivity)
  have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have h1 := h X.α X.pos (ε / 48) (by positivity) (by linarith) s y m hm1 (ε * r / 2)
    (by positivity) S X rfl
  calc _ ≤ X.law.real {ω | ∃ j : ℤ, |j - y| ≤ m ∧ ε / 48 * (m : ℝ) + ε * r / 2 <
          |X.score 0 (s : ℝ) 0 j ω - X.score 0 (s : ℝ) 0 y ω|} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨z, hz, hq⟩
        refine ⟨z, ?_, lt_of_le_of_lt ?_ hq⟩
        · have e : (((z - y).natAbs : ℕ) : ℝ) ≤ 24 * r := by
            rw [Nat.cast_natAbs]; push_cast; exact hz
          have := Nat.le_floor e
          rw [Int.abs_eq_natAbs]
          exact_mod_cast this
        · nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε / 48)]
    _ ≤ _ := h1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC.le
        have e1 : (ε / 48) ^ p = (1 / 48) ^ p * ε ^ p := by
          rw [← Real.mul_rpow (by norm_num) hε.le]; congr 1; ring
        have e2 : ε ^ (p + 1) = ε ^ p * ε := by rw [Real.rpow_add hε, Real.rpow_one]
        have e3 : 0 ≤ c * (1 / 48) ^ p * ε ^ p := by positivity
        rw [e1, e2]
        have e4 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        calc c * (1 / 48) ^ p / 2 * (ε ^ p * ε) * r
            = c * (1 / 48) ^ p * ε ^ p * (ε * r / 2) := by ring
          _ ≤ c * (1 / 48) ^ p * ε ^ p * ((m : ℝ) + ε * r / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) e3
          _ = _ := by ring

end TetrominoDeposition.Mix.LocalMotion
