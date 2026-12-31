/-
Le Chen. A meeting at the middle cut and the gain at all integer prices. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLowerWindow
public import TetrominoDeposition.Cell.MeetingClosure
public import TetrominoDeposition.Cell.PriceMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.IncrementLower

open Graphical Competition

universe u

/-- At tilt zero, keep the deterministic order in both searches.
The duration used in the meeting estimate is t minus the middle cut. -/
lemma common_cut (α : unitInterval) (ha : 0 < α) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        ∀ t : Time, 2 ≤ (t : ℝ) → ∀ j : ℕ, 1 ≤ j →
          (j : ℝ) * (1 + scoreMAD P N B t 0) ^ 2 ≤ d * ((t : ℝ) / 2) →
          let H := fun ω => ((N ω, B ω), fun _ : ℤ × ℕ => false)
          3/4 ≤ P.real {ω | ancestor 0 (t/2) t (H ω) 0 = ancestor 0 (t/2) t (H ω) j} := by
  obtain ⟨C, hC, hm⟩ := fixedMeeting.{u} α ha
  let K := 8 * (C + 1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨bandCutoff K, by unfold bandCutoff; positivity, ?_⟩
  intro Ω _ P _ N B h t ht j hj hfit H
  have htime : (t : ℝ) - ((t/2 : Time) : ℝ) = (t : ℝ) / 2 := by
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    ring
  have hk : 1 ≤ (t : ℝ) - ((t/2 : Time) : ℝ) := by rw [htime]; linarith
  have hL := mad_nonneg P N B t 0
  obtain ⟨a, hb⟩ := mean_band h t 0 hK
  have hbad := hm 0 (Or.inl rfl) Ω P N B _ h (fixed_order h) 0 (t/2) t
    hk j hj a _ _ (by positivity) hb
  rw [htime] at hbad
  have hu := hbad.trans (enough_time (by linarith) hC rfl hL hfit)
  let A := {ω | ancestor 0 (t/2) t (H ω) 0 = ancestor 0 (t/2) t (H ω) j}
  have hp := measureReal_union_le (μ := P) A Aᶜ
  rw [union_compl_self, probReal_univ] at hp
  change P.real Aᶜ ≤ 1/4 at hu
  change 3/4 ≤ P.real A
  linarith

/-- The sum is a convergent sum, computed by the all-price identity.
For the unhalved second moment it yields a gain of at least c per step. -/
lemma gain (α : unitInterval) (ha : 0 < α) (hp : IncrementPrices.{u} α) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        ∀ t : Time, 2 ≤ (t : ℝ) → ∀ j : ℕ, 1 ≤ j →
          (j : ℝ) * (1 + scoreMAD P N B t 0) ^ 2 ≤ d * ((t : ℝ) / 2) →
          c ≤ flatMoment P N B t ((j : ℤ) + 1) 2 - flatMoment P N B t j 2 := by
  obtain ⟨c, hc, hcost⟩ := hp
  obtain ⟨d, hd, hcut⟩ := common_cut.{u} α ha
  refine ⟨c, d, hc, hd, ?_⟩
  intro Ω _ P _ N B h t ht j hj hfit
  have hprob := hcut Ω P N B h t ht j hj hfit
  have hsum := (priceMoments.{u}.2 α Ω P N B h t j (by exact_mod_cast hj)).2.2.2.1
  have hprice := hcost Ω P N B h t ht j hj
  rw [hsum.tsum_eq] at hprice
  linarith only [hprice, mul_le_mul_of_nonneg_left hprob hc.le, hc]

end TetrominoDeposition.Cell.IncrementLower
