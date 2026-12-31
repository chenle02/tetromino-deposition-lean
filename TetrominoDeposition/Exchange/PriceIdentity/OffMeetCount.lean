/-
Le Chen. Off MeetBy the total original-launch WinMeetPair count vanishes on good clocks.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.OrigCountMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma origWinCount_eq_zero_of_not_meetBy {n : Counts} {b : Bits} {hor : Time}
    (hreg : regular n) {l : Ordered.Offers} {z zIns : ℤ} {horReal : ℝ}
    (hhor : (hor : ℝ) = horReal)
    (hM : ¬ PriceSample.MeetBy n b hor horReal l) :
    origWinCount n b hor l z zIns = 0 := by
  classical
  unfold origWinCount
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k < fieldOf n b (zIns, true) hor := Finset.mem_range.mp hk
  have hstream : regular (stream true n b) := ((decomposition n hreg b).2 true).1
  have hpoint_eq : point (fieldOf n b) (zIns, true) hor k =
      arrival (fun i => fieldOf n b (i, true)) zIns hor k := rfl
  have hspec := arrival_spec (n := fun i => fieldOf n b (i, true)) hstream hk'
  rw [← hpoint_eq] at hspec
  have hu0 : (0:ℝ) < (point (fieldOf n b) (zIns, true) hor k : ℝ) := by
    have h0 : 0 < point (fieldOf n b) (zIns, true) hor k := hspec.1.1
    exact_mod_cast h0
  have huk_le : point (fieldOf n b) (zIns, true) hor k ≤ hor :=
    arrival_horizon (fun i => fieldOf n b (i, true)) zIns hor k
  have hu_le : (point (fieldOf n b) (zIns, true) hor k : ℝ) ≤ horReal := by
    rw [← hhor]
    exact_mod_cast huk_le
  apply ite_eq_right
  intro hW
  exact hM (winMeetPair_imp_meetBy hu0 hu_le hW)

lemma totalWinCount_eq_zero_of_not_meetBy {n : Counts} {b : Bits} {hor : Time}
    (hreg : regular n) {l : Ordered.Offers} {horReal : ℝ}
    (hhor : (hor : ℝ) = horReal)
    (hM : ¬ PriceSample.MeetBy n b hor horReal l) :
    totalWinCount n b hor l = 0 := by
  unfold totalWinCount
  have hz : ∀ z : ℤ, origWinCount n b hor l z z + origWinCount n b hor l z (z + 1) = 0 := by
    intro z
    rw [origWinCount_eq_zero_of_not_meetBy hreg hhor hM,
      origWinCount_eq_zero_of_not_meetBy hreg hhor hM, add_zero]
  rw [tsum_congr hz]
  exact tsum_zero

end TetrominoDeposition.Exchange.PriceIdentity
