/-
Le Chen. The variance at one site for flat initial heights. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Endgame.FlatOrderTarget
public import TetrominoDeposition.Endgame.DyadicClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

universe u

/-- The real window between two consecutive dyadic ages. -/
lemma flatOrderWindow {S : Shells.Variables.Scales} {v : ℝ → ℝ} (phys : S.Physical v) :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, s ≤ t → t ≤ 2 * s →
      1 * S.B s ≤ S.B t ∧ S.B t ≤ 2 * S.B s := by
  filter_upwards [eventually_ge_atTop S.t₀] with s hs
  intro t hst ht
  have hs0 := zero_lt_one.trans_le (phys.t₀_ge.trans hs)
  have hr := (phys.ratios s t hs hst).2.2
  have hdiv : t / s ≤ 2 := (div_le_iff₀ hs0).mpr ht
  have hsqrt : Real.sqrt (t / s) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv.trans (by norm_num)⟩
  rw [one_mul]
  exact ⟨phys.mono hs0 (hs0.trans_le hst) hst,
    (div_le_iff₀ (phys.pos s hs0)).mp (hr.trans hsqrt)⟩

/-- Use the common constants on the solution chosen for the ring argument. -/
lemma commonFlatOrder_apply {α : unitInterval} (order : CommonFlatOrder.{u} α) :
    Ring.Crossover.FlatOrder.{u} α := by
  obtain ⟨c, C, s, hc, hcc, hs, all⟩ := order
  intro Ω _ P _ N M hm H hH
  exact ⟨c, C, s, hc, hc.trans_le hcc, hs, fun t ht => (all Ω P N M hm H hH t ht).2⟩

/-- First determine the order of B² without choosing a space. Then combine
the two comparisons, retaining the square integrability of the flat height. -/
theorem flatOrderSupply : FlatOrderSupply.{u} := by
  intro α ha S v R phys tails profiles cube dbl
  have hp : ∀ᶠ t : ℝ in atTop, 0 < S.B t :=
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht => phys.pos t (zero_lt_one.trans_le ht)
  obtain ⟨b₁, b₂, s, hb, _, _, scale⟩ :=
    dyadicOrder R S.B (fun t => S.B t ^ 2) hp cube dbl
      ⟨1, 2, zero_lt_one, by norm_num, flatOrderWindow phys⟩
      ⟨1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall fun t => by simp⟩
  obtain ⟨k, K, a, hk, hK, ha1, compareAt⟩ :=
    Cell.fixedVariance.{u} α v S.B ha (Cell.Direction.grows phys) tails profiles
  suffices order : CommonFlatOrder.{u} α from ⟨order, commonFlatOrder_apply order⟩
  refine ⟨k * b₁, max (k * b₁) (K * b₂), max a s, mul_pos hk hb, le_max_left _ _,
    ha1.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N M hm H hH t ht
  have hat := le_of_max_le_left ht
  obtain ⟨mem, lo, hi⟩ := (compareAt Ω P N M hm).2 H hH t hat
  obtain ⟨bl, bu⟩ := scale t (le_of_max_le_right ht)
  refine ⟨mem, ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left bl hk.le).trans lo
  · have ht0 := zero_le_one.trans (ha1.trans hat)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (k * b₁) (K * b₂))
      (Real.rpow_nonneg ht0 (2 / 3 : ℝ)))
    rw [mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left bu hK.le)

end TetrominoDeposition.Endgame
