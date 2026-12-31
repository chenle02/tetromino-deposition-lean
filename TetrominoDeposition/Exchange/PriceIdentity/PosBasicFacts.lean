/-
Le Chen. Basic rightmost winner site facts and spreading rational agreement
of posA and posJ to non-ring times in an open interval.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PosCutConst
public import TetrominoDeposition.Exchange.PriceIdentity.WinMeetPairMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable Speed.AffineTails

lemma posA_mem_winSitesA {n : Counts} {b : Bits} {hor s : Time}
    (hn : good n) (hs : s ≤ hor) (l : Ordered.Offers) :
    PriceSample.posA n b hor l s ∈ PriceSample.winSitesA n b hor l s := by
  have hfin := winSitesA_finite_of_good (b := b) hn hs l
  have hne := winSitesA_nonempty_of_good (b := b) hn hs l
  exact Int.csSup_mem hne hfin.bddAbove

lemma posJ_mem_winSitesJ {n : Counts} {b : Bits} {hor s : Time}
    (hn : good n) (hs : s ≤ hor) (l : Ordered.Offers) :
    PriceSample.posJ n b hor l s ∈ PriceSample.winSitesJ n b hor l s := by
  have hfin := winSitesJ_finite_of_good (b := b) hn hs l
  have hne := winSitesJ_nonempty_of_good (b := b) hn hs l
  exact Int.csSup_mem hne hfin.bddAbove

lemma posA_posJ_eq_between {n : Counts} {b : Bits} {hor s₁ s₂ : Time}
    (hn : good n) (hs1 : s₁ ≤ hor) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    PriceSample.posA n b hor l s₁ = PriceSample.posA n b hor l s₂ ∧
      PriceSample.posJ n b hor l s₁ = PriceSample.posJ n b hor l s₂ :=
  ⟨posA_eq_between hn hs1 hs12 hs2 l hno, posJ_eq_between hn hs1 hs12 hs2 l hno⟩

lemma posA_eq_posJ_at_of_between {n : Counts} {b : Bits} {hor : Time}
    (hn : good n) (l : Ordered.Offers) {u : Time} {e : ℚ} {s : Time}
    (he : (0:ℝ) < (e : ℝ)) (hs0 : (0:ℝ) < (s : ℝ)) (hsu : (s : ℝ) < (u : ℝ))
    (hse : (u : ℝ) - (e : ℝ) < (s : ℝ)) (hsle : s ≤ hor) (huhor : u ≤ hor)
    (hsJ : (s : ℝ) ∉ ringTimesSet n hor (winBoxAll n hor l))
    (hq : ∀ q : ℚ, (u : ℝ) - (e : ℝ) < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < (u : ℝ) →
      PriceSample.posA n b hor l (Real.toNNReal (q : ℝ)) =
        PriceSample.posJ n b hor l (Real.toNNReal (q : ℝ))) :
    PriceSample.posA n b hor l s = PriceSample.posJ n b hor l s := by
  have hfin := (ringTimesSet_finite (t := hor) (J := winBoxAll n hor l) hn.1)
  have hOpen : IsOpen ((ringTimesSet n hor (winBoxAll n hor l))ᶜ) := hfin.isClosed.isOpen_compl
  have hsr : (s : ℝ) ∈ (ringTimesSet n hor (winBoxAll n hor l))ᶜ := hsJ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen (s : ℝ) hsr
  let δ : ℝ := min (ε / 2) (min ((s : ℝ)) (min ((s : ℝ) - ((u : ℝ) - (e : ℝ))) ((u : ℝ) - (s : ℝ))))
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by linarith) (lt_min hs0 (lt_min (by linarith) (by linarith)))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδs : δ ≤ (s : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδe : δ ≤ (s : ℝ) - ((u : ℝ) - (e : ℝ)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδu : δ ≤ (u : ℝ) - (s : ℝ) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨q : ℚ, hq1, hq2⟩ := exists_rat_btwn (by linarith : (s : ℝ) - δ < (s : ℝ) + δ)
  have hqe : (u : ℝ) - (e : ℝ) < (q : ℝ) := by linarith
  have hqu : (q : ℝ) < (u : ℝ) := by linarith
  have hq0 : (0:ℝ) < (q : ℝ) := by linarith
  have hqdist : |(q : ℝ) - (s : ℝ)| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  have hqJ : (q : ℝ) ∉ ringTimesSet n hor (winBoxAll n hor l) := by
    have hmem : (q : ℝ) ∈ Metric.ball (s : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hqdist
    exact hball hmem
  have hQle : Real.toNNReal (q : ℝ) ≤ hor := by
    have hc : ((Real.toNNReal (q : ℝ)) : ℝ) ≤ (hor : ℝ) := by
      rw [Real.coe_toNNReal _ (le_of_lt hq0)]
      have hus : (u : ℝ) ≤ (hor : ℝ) := by exact_mod_cast huhor
      linarith
    exact_mod_cast hc
  have hqeq := hq q hqe hq0 hqu
  rcases le_total s (Real.toNNReal (q : ℝ)) with hle | hle
  · have h1 : PriceSample.posA n b hor l s = PriceSample.posA n b hor l (Real.toNNReal (q : ℝ)) := by
      apply posA_eq_between hn hsle hle hQle l
      intro r hr hmem
      have hballR : r ∈ Metric.ball (s : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr1 : (s : ℝ) < r := by exact_mod_cast hmem.1
        have hr2 : r ≤ ((Real.toNNReal (q : ℝ)) : ℝ) := by exact_mod_cast hmem.2
        rw [Real.coe_toNNReal _ (le_of_lt hq0)] at hr2
        constructor <;> linarith
      exact hball hballR hr
    have h2 : PriceSample.posJ n b hor l s = PriceSample.posJ n b hor l (Real.toNNReal (q : ℝ)) := by
      apply posJ_eq_between hn hsle hle hQle l
      intro r hr hmem
      have hballR : r ∈ Metric.ball (s : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr1 : (s : ℝ) < r := by exact_mod_cast hmem.1
        have hr2 : r ≤ ((Real.toNNReal (q : ℝ)) : ℝ) := by exact_mod_cast hmem.2
        rw [Real.coe_toNNReal _ (le_of_lt hq0)] at hr2
        constructor <;> linarith
      exact hball hballR hr
    rw [h1, h2]
    exact hqeq
  · have h1 : PriceSample.posA n b hor l (Real.toNNReal (q : ℝ)) = PriceSample.posA n b hor l s := by
      apply posA_eq_between hn hQle hle hsle l
      intro r hr hmem
      have hballR : r ∈ Metric.ball (s : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr1 : ((Real.toNNReal (q : ℝ)) : ℝ) < r := by exact_mod_cast hmem.1
        have hr2 : r ≤ (s : ℝ) := by exact_mod_cast hmem.2
        rw [Real.coe_toNNReal _ (le_of_lt hq0)] at hr1
        constructor <;> linarith
      exact hball hballR hr
    have h2 : PriceSample.posJ n b hor l (Real.toNNReal (q : ℝ)) = PriceSample.posJ n b hor l s := by
      apply posJ_eq_between hn hQle hle hsle l
      intro r hr hmem
      have hballR : r ∈ Metric.ball (s : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr1 : ((Real.toNNReal (q : ℝ)) : ℝ) < r := by exact_mod_cast hmem.1
        have hr2 : r ≤ (s : ℝ) := by exact_mod_cast hmem.2
        rw [Real.coe_toNNReal _ (le_of_lt hq0)] at hr1
        constructor <;> linarith
      exact hball hballR hr
    rw [← h1, ← h2]
    exact hqeq

end TetrominoDeposition.Exchange.PriceIdentity
