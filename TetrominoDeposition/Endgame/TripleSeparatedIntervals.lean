/-
Le Chen. The inner sites and the two outer windows. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedRecords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

/-- Index every bond by its left endpoint. -/
def central (r : ℕ) : Set ℤ := Set.Ico (-((r / 2 : ℕ) : ℤ)) (r / 2 : ℕ)

lemma in_box {i y : ℤ} {k : ℕ} (h : distance i y ≤ (k : ℝ)) :
    -(k : ℤ) ≤ i - y ∧ i - y ≤ (k : ℤ) := by
  rw [distance, abs_le] at h
  exact_mod_cast h

lemma middle_box {r : ℕ} (hr : 2 ≤ r) (i : ℤ)
    (hi : distance i 0 ≤ ((r / 8 : ℕ) : ℝ)) : i ∈ central r := by
  have := in_box hi
  rw [central, Set.mem_Ico]
  omega

lemma right_box {r : ℕ} (hr : 2 ≤ r) (i : ℤ)
    (hi : distance i r ≤ ((r / 8 : ℕ) : ℝ)) : i ∈ (central r)ᶜ := by
  have := in_box hi
  rw [Set.mem_compl_iff, central, Set.mem_Ico]
  omega

lemma left_box {r : ℕ} (hr : 2 ≤ r) (i : ℤ)
    (hi : distance i (-(r : ℤ)) ≤ ((r / 8 : ℕ) : ℝ)) : i ∈ (central r)ᶜ := by
  have := in_box hi
  rw [Set.mem_compl_iff, central, Set.mem_Ico]
  omega

lemma record_sum {Ω : Type*} {S : Set ℤ} (data : LocalData Ω) (w : Ω × Profile ℝ)
    (a b : ℤ) (hab : a ≤ b) (hs : Set.Ico a b ⊆ S) :
    spanSum (record S data w).2 a b = w.2 b - w.2 a := by
  calc
    _ = spanSum (bonds w.2) a b := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      have hi : a + (k : ℤ) ∈ Set.Ico a b := by rw [Set.mem_Ico]; omega
      exact (record_at data w (hs hi)).2.2
    _ = _ := by
      refine spanSum_eq (y := a) (r := distance b a) (fun _ _ _ => rfl) ?_ le_rfl hab
      simp [distance]

lemma radius_ge_two {b : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ b n) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ Doubling.radius b ε n := by
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb, ht.eventually (eventually_ge_atTop 2)] with n h hn
  have hx : 2 ≤ (n : ℝ) ^ ε * b n ^ 2 :=
    le_trans hn (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  have hr : (n : ℝ) ^ ε * b n ^ 2 ≤ (Doubling.radius b ε n : ℝ) := Nat.le_ceil _
  exact_mod_cast hx.trans hr

end TetrominoDeposition.Endgame.Triple.Separation
