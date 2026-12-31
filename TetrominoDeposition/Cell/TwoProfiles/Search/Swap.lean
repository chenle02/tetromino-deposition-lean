/-
Le Chen. Exchanging the two crossing paths gives one start reaching both ends. Book, Chapter
15: the total reward is unchanged by the exchange and neither individual reward can exceed the
flat maximum.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Excess

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {n : Counts} {b : Marks} {t : Time}

/-- Any weight to y is at most the flat height at y. -/
lemma weight_le_flat (hn : good n) {x y q : ℤ} (hq : q ∈ weightsAt n b 0 t x y) :
    (q : ℝ) ≤ flow realStep n b 0 0 t y := by
  obtain ⟨cs, hr⟩ := hq
  have h := (profile_max (b := b) (s := 0) (t := t) (y := y) hn 0).2
    (mem_image_of_mem (Cell.offer 0) (show (cs, x, q) ∈ routes n b 0 t y from hr))
  simpa [Cell.offer] using h

/-- Paths from X₀ to 0 and from Xₘ to m > 0 that start in reversed order
(Xₘ ≤ X₀). After the exchange, Xₘ reaches both ends; its flat losses are at
most the sum of the two original losses, and the original loss at m. -/
lemma swap_both_ends (hn : good n) {X₀ Xₘ Q₀ Qₘ : ℤ} {m : ℤ} (hm : 0 < m)
    (h₀ : Q₀ ∈ weightsAt n b 0 t X₀ 0) (hₘ : Qₘ ∈ weightsAt n b 0 t Xₘ m) (hX : Xₘ ≤ X₀) :
    passage n b 0 t Xₘ 0 ≠ ⊥ ∧ passage n b 0 t Xₘ m ≠ ⊥ ∧
      flow realStep n b 0 0 t 0 - fromStart n b t Xₘ 0 ≤
        (flow realStep n b 0 0 t 0 - Q₀) + (flow realStep n b 0 0 t m - Qₘ) ∧
      flow realStep n b 0 0 t m - fromStart n b t Xₘ m ≤ flow realStep n b 0 0 t m - Qₘ := by
  obtain ⟨c₀, r₀⟩ := h₀
  obtain ⟨cₘ, rₘ⟩ := hₘ
  obtain ⟨_, _, w₀, wₘ, s₀, sₘ, he⟩ :=
    Exchange.exchangeStarts n b hn.1 0 t (zero_le (a := t)) 0 m hm c₀ cₘ X₀ Xₘ Q₀ Qₘ r₀ rₘ hX
  have hw₀ : w₀ ∈ weightsAt n b 0 t Xₘ 0 := ⟨_, s₀⟩
  have hwₘ : wₘ ∈ weightsAt n b 0 t X₀ m := ⟨_, sₘ⟩
  have hQₘ : Qₘ ∈ weightsAt n b 0 t Xₘ m := ⟨_, rₘ⟩
  have p₀ := best_weight hn (zero_le (a := t)) hw₀
  have pₘ := best_weight hn (zero_le (a := t)) hQₘ
  have n₀ : passage n b 0 t Xₘ 0 ≠ ⊥ := ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le p₀)
  have nₘ : passage n b 0 t Xₘ m ≠ ⊥ := ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le pₘ)
  obtain ⟨a₀, ha₀, -, fa₀⟩ := fromStart_eq hn n₀
  obtain ⟨aₘ, haₘ, -, faₘ⟩ := fromStart_eq hn nₘ
  rw [ha₀, WithBot.coe_le_coe] at p₀
  rw [haₘ, WithBot.coe_le_coe] at pₘ
  have hf := weight_le_flat hn hwₘ
  have p₀' : (w₀ : ℝ) ≤ a₀ := by exact_mod_cast p₀
  have pₘ' : (Qₘ : ℝ) ≤ aₘ := by exact_mod_cast pₘ
  have he' : (w₀ : ℝ) + wₘ = Q₀ + Qₘ := by exact_mod_cast he
  refine ⟨n₀, nₘ, ?_, ?_⟩
  · rw [fa₀]; linarith
  · rw [faₘ]; linarith

end TetrominoDeposition.Cell.TwoProfiles
