/-
Le Chen. Pointwise bridge from WinMeetPair on insertAt-decoded fields to
PriceSample.insEvent on original counts and bits.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PosBelowCong
public import TetrominoDeposition.Exchange.PriceIdentity.WinMeetPairMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma winMeetPair_field_decode {n : Counts} (hn : regular n) (b : Bits) (hor : Time)
    (l : Ordered.Offers) (z : ℤ) (u : Time) (hu : u ≤ hor) :
    WinMeetPair (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) hor l z u ((u : ℝ)) ↔
      WinMeetPair n b hor l z u ((u : ℝ)) := by
  have hA := posA_field_decode hn b hor u hu l
  have hJ := posJ_field_decode hn b hor u hu l
  have hposQ (q : ℚ) (hq0 : 0 < (q : ℝ)) (hqu : (q : ℝ) < (u : ℝ)) :
      PriceSample.posA (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) hor l (Real.toNNReal (q:ℝ)) =
        PriceSample.posA n b hor l (Real.toNNReal (q:ℝ)) ∧
      PriceSample.posJ (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) hor l (Real.toNNReal (q:ℝ)) =
        PriceSample.posJ n b hor l (Real.toNNReal (q:ℝ)) := by
    have hQle : Real.toNNReal (q : ℝ) ≤ hor := by
      have hc : ((Real.toNNReal (q : ℝ)) : ℝ) ≤ (hor : ℝ) := by
        rw [Real.coe_toNNReal _ (le_of_lt hq0)]
        exact le_trans (le_of_lt hqu) (by exact_mod_cast hu)
      exact_mod_cast hc
    exact ⟨posA_field_decode hn b hor _ hQle l, posJ_field_decode hn b hor _ hQle l⟩
  unfold WinMeetPair
  constructor
  · rintro ⟨ha, hj, e, he, hq⟩
    refine ⟨hA.symm.trans ha, hJ.symm.trans hj, e, he, ?_⟩
    intro q h1 h2 h3
    have hp := hposQ q h2 h3
    exact hp.1.symm.trans ((hq q h1 h2 h3).trans hp.2)
  · rintro ⟨ha, hj, e, he, hq⟩
    refine ⟨hA.trans ha, hJ.trans hj, e, he, ?_⟩
    intro q h1 h2 h3
    have hp := hposQ q h2 h3
    exact hp.1.trans ((hq q h1 h2 h3).trans hp.2.symm)

lemma insertAt_winMeetPair_iff {n : Counts} {b : Bits} (hn : good n) {zIns : ℤ} {u : Time}
    (hu : 0 < u) (hq : ∀ a, ¬ ring n a u) {hor : Time} (huhor : u ≤ hor)
    (horReal : ℝ) (l : Ordered.Offers) (z : ℤ) (o : Cut)
    (ho1 : o.1 = horReal - (u : ℝ)) (ho2 : o.2 = z) :
    WinMeetPair
        (countsOf (insertAt (zIns, true) u (fieldOf n b)))
        (bitsOf hor (insertAt (zIns, true) u (fieldOf n b))) hor l z u ((u : ℝ)) ↔
      PriceSample.insEvent n b hor horReal l o zIns := by
  rw [insertAt_eq_fieldOf hn.1 b zIns u]
  have hreg : regular (Ages.Insert.addRing zIns u n) :=
    Ages.Insert.regular_add hn.1 hu hq
  rw [winMeetPair_field_decode hreg _ hor l z u huhor]
  have hrReal : horReal - o.1 = (u : ℝ) := by
    rw [ho1]
    exact sub_sub_cancel horReal (u : ℝ)
  have hrClock : (horReal - o.1).toNNReal = u := by
    rw [hrReal]
    exact_mod_cast Real.coe_toNNReal (u : ℝ) u.coe_nonneg
  rw [insEvent_eq_winMeetPair]
  rw [hrClock, ho2, hrReal]

end TetrominoDeposition.Exchange.PriceIdentity
