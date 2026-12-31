/-
Le Chen. For an E launch at site a, dA and dJ below the ring equal launchArr
(T_a) applied at cut u, on any finite cut-position set.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeAtValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma one_add_max_self (x : WithBot ℝ) :
    max x (((1 : ℝ) : WithBot ℝ) + x) = ((1 : ℝ) : WithBot ℝ) + x := by
  cases x with
  | bot => simp
  | coe r =>
    rw [← WithBot.coe_add]
    apply max_eq_right
    apply WithBot.coe_le_coe.mpr
    norm_num

lemma le_one_add_self (x : WithBot ℝ) : x ≤ (1 : WithBot ℝ) + x := by
  cases x with
  | bot => exact bot_le
  | coe r =>
    rw [← WithBot.coe_one, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (by linarith)

lemma zero_add_self_max (x : WithBot ℝ) :
    (((0 : ℝ) : WithBot ℝ) + x) = x := by
  rw [show (((0 : ℝ) : WithBot ℝ)) = (0 : WithBot ℝ) from rfl, zero_add]

lemma exists_dA_dJ_launchArr_below {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = true)
    (l : Ordered.Offers) (Yfin : Finset ℤ) (hYne : Yfin.Nonempty) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ y ∈ Yfin,
      (PriceSample.dA n b s hor l y =
        PriceSample.launchArr a (PriceSample.dA n b u hor l) y) ∧
      (PriceSample.dJ n b s hor l y =
        PriceSample.launchArr a (PriceSample.dJ n b u hor l) y) := by
  obtain ⟨s_lo, hsu, hdA⟩ := dA_jump_E_of_mark hn hex hu0 huh hra hmark l Yfin hYne
  obtain ⟨s_lo', hsu', hdJ⟩ := dJ_jump_E_of_mark hn hex hu0 huh hra hmark l Yfin hYne
  refine ⟨max s_lo s_lo', by apply max_lt hsu hsu', ?_⟩
  intro s hs y hy
  have hsA : s ∈ Ioo s_lo u :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
  have hsJ : s ∈ Ioo s_lo' u :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
  constructor
  · rw [hdA s hsA y hy]
    by_cases hy0 : y = a
    · subst y
      simp [PriceSample.launchArr, add_comm]
      exact le_one_add_self _
    · by_cases hyne : y = a - 1 ∨ y = a + 1
      · simp [PriceSample.launchArr, hy0, hyne]
      · simp [PriceSample.launchArr, hy0, hyne]
  · rw [hdJ s hsJ y hy]
    by_cases hy0 : y = a
    · subst y
      simp [PriceSample.launchArr, add_comm]
      exact le_one_add_self _
    · by_cases hyne : y = a - 1 ∨ y = a + 1
      · simp [PriceSample.launchArr, hy0, hyne]
      · simp [PriceSample.launchArr, hy0, hyne]

end TetrominoDeposition.Exchange.PriceIdentity
