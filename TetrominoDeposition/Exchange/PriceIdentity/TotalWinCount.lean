/-
Le Chen. Computing totalWinCount from the unique WinMeetPair launch time on
good clocks, proving the FirstMeetingCount core (A).
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.UStar
public import TetrominoDeposition.Exchange.PriceIdentity.OffMeetCount
public import TetrominoDeposition.Exchange.PriceIdentity.MeetingFromCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma point_eq_arrival_stream {n : Counts} {b : Bits} (zIns : ℤ) (hor : Time) (k : ℕ) :
    point (fieldOf n b) (zIns, true) hor k =
      arrival (stream true n b) zIns hor k := rfl

lemma point_ring_of_lt {n : Counts} {b : Bits} (hreg : regular n) {zIns : ℤ}
    {hor : Time} {k : ℕ} (hk : k < fieldOf n b (zIns, true) hor) :
    ring (stream true n b) zIns (point (fieldOf n b) (zIns, true) hor k) := by
  have hstream : regular (stream true n b) := ((decomposition n hreg b).2 true).1
  have hk' : k < (stream true n b) zIns hor := hk
  have hspec := arrival_spec (n := stream true n b) hstream hk'
  rw [← point_eq_arrival_stream (n := n) (b := b) zIns hor k] at hspec
  exact hspec.1

lemma point_le_hor {n : Counts} {b : Bits} (zIns : ℤ) (hor : Time) (k : ℕ) :
    point (fieldOf n b) (zIns, true) hor k ≤ hor :=
  arrival_horizon (stream true n b) zIns hor k

lemma point_pos_real {n : Counts} {b : Bits} (hreg : regular n) {zIns : ℤ}
    {hor : Time} {k : ℕ} (hk : k < fieldOf n b (zIns, true) hor) :
    (0 : ℝ) < ((point (fieldOf n b) (zIns, true) hor k : Time) : ℝ) := by
  have hring := point_ring_of_lt (b := b) hreg hk
  have h0 : (0 : Time) < point (fieldOf n b) (zIns, true) hor k := hring.1
  exact_mod_cast h0

lemma point_lt_point_of_lt {n : Counts} {b : Bits} (hreg : regular n) {zIns : ℤ}
    {hor : Time} {j k : ℕ} (hjk : j < k) (hk : k < fieldOf n b (zIns, true) hor) :
    point (fieldOf n b) (zIns, true) hor j < point (fieldOf n b) (zIns, true) hor k := by
  have hstream : regular (stream true n b) := ((decomposition n hreg b).2 true).1
  have hk' : k < (stream true n b) zIns hor := hk
  have h := arrival_order (n := stream true n b) hstream hjk hk'
  rwa [← point_eq_arrival_stream (n := n) (b := b) zIns hor j,
    ← point_eq_arrival_stream (n := n) (b := b) zIns hor k] at h

/-- Zero for one `(z, zIns)` sum when no launch index reaches `u₀`. -/
lemma origWinCount_eq_zero_of_no_k {n : Counts} {b : Bits} {hor : Time}
    (hreg : regular n) (l : Ordered.Offers) (z zIns : ℤ) {u₀ : Time}
    (huniq : ∀ (z' : ℤ) (r : Time), 0 < (r : ℝ) → r ≤ hor →
      WinMeetPair n b hor l z' r (r : ℝ) → r = u₀)
    (hno : ∀ k, k < fieldOf n b (zIns, true) hor →
      point (fieldOf n b) (zIns, true) hor k ≠ u₀) :
    origWinCount n b hor l z zIns = 0 := by
  unfold origWinCount
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k < fieldOf n b (zIns, true) hor := Finset.mem_range.mp hk
  apply ite_eq_right
  intro hW
  exact hno k hk' (huniq z _ (point_pos_real hreg hk') (point_le_hor zIns hor k) hW)

/-- One for one `(z, zIns)` sum when `k₀` has point `u₀` and `WinMeetPair z` holds at `u₀`. -/
lemma origWinCount_eq_one_of_k₀ {n : Counts} {b : Bits} {hor : Time}
    (hreg : regular n) (l : Ordered.Offers) (z zIns : ℤ) {u₀ : Time}
    (hW₀ : WinMeetPair n b hor l z u₀ (u₀ : ℝ))
    (huniq : ∀ (z' : ℤ) (r : Time), 0 < (r : ℝ) → r ≤ hor →
      WinMeetPair n b hor l z' r (r : ℝ) → r = u₀)
    {k₀ : ℕ} (hk₀ : k₀ < fieldOf n b (zIns, true) hor)
    (hk₀_pt : point (fieldOf n b) (zIns, true) hor k₀ = u₀) :
    origWinCount n b hor l z zIns = 1 := by
  unfold origWinCount
  rw [Finset.sum_eq_single k₀]
  · rw [hk₀_pt]
    exact ite_eq_left hW₀
  · intro k hk hkne
    apply ite_eq_right
    intro hW
    have hk' : k < fieldOf n b (zIns, true) hor := Finset.mem_range.mp hk
    have hpt_ne : point (fieldOf n b) (zIns, true) hor k ≠ u₀ := by
      intro hpt
      rcases lt_trichotomy k k₀ with hlt | heq | hgt
      · have hlt_pt := point_lt_point_of_lt (b := b) hreg hlt hk₀
        rw [hk₀_pt] at hlt_pt
        rw [hpt] at hlt_pt
        exact absurd hlt_pt (lt_irrefl _)
      · exact hkne heq
      · have hlt_pt := point_lt_point_of_lt (b := b) hreg hgt hk'
        rw [hk₀_pt] at hlt_pt
        rw [hpt] at hlt_pt
        exact absurd hlt_pt (lt_irrefl _)
    exact hpt_ne (huniq z _ (point_pos_real hreg hk') (point_le_hor zIns hor k) hW)
  · intro hnotin
    exact absurd (Finset.mem_range.mpr hk₀) hnotin

/-- `origWinCount` vanishes for `z'` different from the unique `WinMeetPair` site. -/
lemma origWinCount_eq_zero_of_ne_z {n : Counts} {b : Bits} {hor : Time}
    (hreg : regular n) (l : Ordered.Offers) {z z' zIns : ℤ} {u₀ : Time}
    (huniq : ∀ (w : ℤ) (r : Time), 0 < (r : ℝ) → r ≤ hor →
      WinMeetPair n b hor l w r (r : ℝ) → r = u₀ ∧ w = z)
    (hne : z' ≠ z) : origWinCount n b hor l z' zIns = 0 := by
  unfold origWinCount
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k < fieldOf n b (zIns, true) hor := Finset.mem_range.mp hk
  apply ite_eq_right
  intro hW
  have hz_eq := (huniq z' _ (point_pos_real hreg hk') (point_le_hor zIns hor k) hW).2
  exact hne hz_eq

/-- On-MeetBy value 1 from the bundled `u` properties. -/
lemma totalWinCount_eq_one_on_meet {n : Counts} {b : Bits} (hreg : regular n)
    {hor : Time} {l : Ordered.Offers} {u : Time} {z : ℤ}
    (_hu0 : 0 < (u : ℝ)) (huhor : u ≤ hor)
    (hW₀ : WinMeetPair n b hor l z u (u : ℝ))
    (hEl : (ring n z u ∧ b (z, leftLim (n z) u) = true) ∨
           (ring n (z + 1) u ∧ b (z + 1, leftLim (n (z + 1)) u) = true))
    (huniq : ∀ (z' : ℤ) (r : Time), 0 < (r : ℝ) → r ≤ hor →
      WinMeetPair n b hor l z' r (r : ℝ) → r = u ∧ z' = z) :
    totalWinCount n b hor l = 1 := by
  have hno_other (z' : ℤ) (zIns : ℤ) (hne : z' ≠ z) :
      origWinCount n b hor l z' zIns = 0 :=
    origWinCount_eq_zero_of_ne_z hreg l (fun w r hr0 hrh hW => huniq w r hr0 hrh hW) hne
  have hEstream (a : ℤ) (ha : ring n a u ∧ b (a, leftLim (n a) u) = true) :
      ring (stream true n b) a u := (stream_ring hreg b true).mpr ha
  have hring_time_unique {zIns : ℤ} (k : ℕ) (hk : k < fieldOf n b (zIns, true) hor)
      (hW : WinMeetPair n b hor l z (point (fieldOf n b) (zIns, true) hor k)
        (((point (fieldOf n b) (zIns, true) hor k) : Time) : ℝ)) :
      point (fieldOf n b) (zIns, true) hor k = u :=
    (huniq z _ (point_pos_real hreg hk) (point_le_hor zIns hor k) hW).1
  -- Build origWinCount value given E stream ring on zIns and no E stream ring on other zIns2
  have hone_of_stream {zIns : ℤ} (hringE : ring (stream true n b) zIns u) :
      origWinCount n b hor l z zIns = 1 := by
    have hstream : regular (stream true n b) := ((decomposition n hreg b).2 true).1
    have hk0lt : leftLim (stream true n b zIns) u < (stream true n b zIns) hor :=
      (arrival_of_ring hstream hringE huhor).1
    have hk0arr : arrival (stream true n b) zIns hor (leftLim (stream true n b zIns) u) = u :=
      (arrival_of_ring hstream hringE huhor).2
    refine origWinCount_eq_one_of_k₀ hreg l z zIns hW₀
      (fun w r hr0 hrh hW => (huniq w r hr0 hrh hW).1) hk0lt ?_
    exact hk0arr
  have hzero_of_no_stream {zIns : ℤ} (hnoE : ¬ ring (stream true n b) zIns u) :
      origWinCount n b hor l z zIns = 0 := by
    refine origWinCount_eq_zero_of_no_k hreg l z zIns
      (fun w r hr0 hrh hW => (huniq w r hr0 hrh hW).1) ?_
    intro k hk hpt
    apply hnoE
    have hpr := point_ring_of_lt hreg hk
    rw [hpt] at hpr
    exact hpr
  unfold totalWinCount
  have htsum : (∑' z' : ℤ,
      (origWinCount n b hor l z' z' + origWinCount n b hor l z' (z' + 1))) =
      origWinCount n b hor l z z + origWinCount n b hor l z (z + 1) := by
    apply tsum_eq_single z
    intro z' hz'
    rw [hno_other z' z' hz', hno_other z' (z' + 1) hz', add_zero]
  rw [htsum]
  rcases hEl with hA | hB
  · have hnoB : ¬ ring (stream true n b) (z + 1) u := by
      intro hringB
      have hra : ring n z u := hA.1
      have hrb : ring n (z + 1) u := (stream_ring hreg b true).mp hringB |>.1
      have heq := ring_unique_site hreg hra hrb
      omega
    rw [hone_of_stream (hEstream z hA), hzero_of_no_stream hnoB, add_zero]
  · have hnoA : ¬ ring (stream true n b) z u := by
      intro hringA
      have hra : ring n z u := (stream_ring hreg b true).mp hringA |>.1
      have hrb : ring n (z + 1) u := hB.1
      have heq := ring_unique_site hreg hra hrb
      omega
    rw [hzero_of_no_stream hnoA, hone_of_stream (hEstream (z + 1) hB), zero_add]

end TetrominoDeposition.Exchange.PriceIdentity

namespace TetrominoDeposition.Exchange

open Graphical Cell Filter
open PriceIdentity

/-- Theorem of the FirstMeetingCount core (A): on `good` clocks, `totalWinCount` equals
the indicator of `MeetBy` for all allowed lists (in fact for all `n` and all `l`). -/
theorem firstMeetingCount : FirstMeetingCount := by
  intro α _hα Ω _ P _ N B W ζ g good hMC hGood
  apply Filter.Eventually.of_forall
  intro n l hl
  have hlj : ∀ k : Fin l.size, l.site k < l.j := by
    intro k
    exact (hl.2 k).1
  intro ω hωG
  have hgn : Graphical.good (N ω) := hGood.2.2.1 ω hωG
  have hhor : (((n : ℝ) ^ (1 + ζ)).toNNReal : ℝ) = (n : ℝ) ^ (1 + ζ) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  by_cases hM : PriceSample.MeetBy (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal)
      ((n : ℝ) ^ (1 + ζ)) l
  · rw [ite_eq_left hM]
    obtain ⟨u, hu0, huhor, hW₀, hEl, huniq⟩ := exists_uStar_of_meetBy hgn hhor l hlj hM
    exact totalWinCount_eq_one_on_meet hgn.1 hu0 huhor hW₀ hEl huniq
  · rw [ite_eq_right hM]
    exact totalWinCount_eq_zero_of_not_meetBy hgn.1 hhor hM

end TetrominoDeposition.Exchange
