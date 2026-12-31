/-
Le Chen. Eventual lower second moments of flat increments. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLowerMeeting

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Competition

namespace IncrementLower

lemma telescope {A : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h₁ : 0 ≤ A 1)
    {n : ℕ} (hn : 2 ≤ n) (h : ∀ j : ℕ, 1 ≤ j → j < n → c ≤ A (j + 1) - A j) :
    c / 2 * n ≤ A n := by
  have lower : ∀ i : ℕ, 1 ≤ i → i ≤ n → c * ((i : ℝ) - 1) ≤ A i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simpa using h₁
    | succ j hj ih =>
      intro hjn
      have hstep := h j hj hjn
      have hprev := ih (Nat.le_of_succ_le hjn)
      rw [Nat.cast_succ]
      linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [lower n (by omega) le_rfl, mul_le_mul_of_nonneg_left hn' hc.le]

end IncrementLower

open IncrementLower

universe u

theorem incrementLowerSupply : IncrementLowerSupply.{u} := by
  intro Ω _ X hs hp
  obtain ⟨c, d, hc, hd, hg⟩ := IncrementLower.gain.{u} X.α X.pos hp
  obtain ⟨δ, C, t₀, hδ, _, hvar⟩ := hs
  refine ⟨c / 2, by positivity, ?_⟩
  intro n hn
  obtain ⟨t₁, hfit⟩ := eventually_fits (C := C) hδ hd n
  refine ⟨max 2 (max t₀ t₁), ?_⟩
  intro t ht H
  obtain ⟨ht₂, ht'⟩ := max_le_iff.mp ht
  obtain ⟨ht₀, ht₁⟩ := max_le_iff.mp ht'
  have hL := (deviation_sq X.clocks t).trans (hvar Ω X.law X.N X.B X.clocks t ht₀)
  have hwindow := hfit t ht₁ _ hL
  let A := fun j : ℕ => flatMoment X.law X.N X.B t j 2
  have h₁ : 0 ≤ A 1 := integral_nonneg fun _ => sq_nonneg _
  have hstep : ∀ j : ℕ, 1 ≤ j → j < n → c ≤ A (j + 1) - A j := by
    intro j hj hjn
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn.le
    have hsmall := (mul_le_mul_of_nonneg_right hj' (sq_nonneg _)).trans hwindow
    simpa only [A, Nat.cast_add, Nat.cast_one] using
      hg Ω X.law X.N X.B X.clocks t ht₂ j hj hsmall
  have hn' := telescope hc h₁ hn hstep
  change c / 2 * n ≤ ∫ ω, (H 0 ω - H n ω) ^ 2 ∂X.law at hn'
  exact hn'.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    sub_sq_comm (H 0 ω) (H n ω)))

end TetrominoDeposition.Cell
