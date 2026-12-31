/-
Le Chen. Explicit values of bridgeAt for E and S launch marks via cell_rule.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.DJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma bridgeAt_self (n : Counts) (b : Bits) (u : Time) (a : ℤ) :
    bridgeAt n b u a a = ((1 : ℝ) : WithBot ℝ) := by
  unfold bridgeAt
  rw [sub_self, ite_eq_left (cell_zero_mem _), cell_weight_zero]
  exact_mod_cast rfl

lemma bridgeAt_E_of_mark {n : Counts} {b : Bits} {u : Time} {a : ℤ}
    (hmark : b (a, leftLim (n a) u) = true) (w : ℤ) :
    bridgeAt n b u a w =
      (if w = a then ((1 : ℝ) : WithBot ℝ)
       else if w = a - 1 ∨ w = a + 1 then ((0 : ℝ) : WithBot ℝ)
       else ⊥) := by
  unfold bridgeAt
  rw [hmark, (cell_rule true).2.1]
  simp only [ite_true]
  by_cases hw0 : w = a
  · rw [ite_eq_left hw0]
    have hsub : w - a = 0 := by omega
    rw [hsub, ite_eq_left (show (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) by simp)]
    rw [cell_weight_zero true]
    norm_num
  · rw [ite_eq_right hw0]
    by_cases hwne : w = a - 1 ∨ w = a + 1
    · rw [ite_eq_left hwne]
      have hsub : w - a ∈ ({-1, 0, 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [ite_eq_left hsub, (cell_rule true).2.2.1 (w - a) hsub]
      have hw_ne0 : w - a ≠ 0 := by omega
      rw [ite_eq_right hw_ne0]
      norm_num
    · rw [ite_eq_right hwne]
      have hnot : (w - a) ∉ ({-1, 0, 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [ite_eq_right hnot]

lemma bridgeAt_S_of_mark {n : Counts} {b : Bits} {u : Time} {a : ℤ}
    (hmark : b (a, leftLim (n a) u) = false) (w : ℤ) :
    bridgeAt n b u a w =
      (if w = a then ((1 : ℝ) : WithBot ℝ) else ⊥) := by
  unfold bridgeAt
  rw [hmark, (cell_rule false).2.1]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hw0 : w = a
  · rw [ite_eq_left hw0]
    have hsub : w - a = 0 := by omega
    rw [hsub, ite_eq_left (show (0 : ℤ) ∈ ({0} : Finset ℤ) by simp), cell_weight_zero]
    norm_num
  · rw [ite_eq_right hw0]
    have hnot : (w - a) ∉ ({0} : Finset ℤ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [ite_eq_right hnot]


lemma dA_jump_E_of_mark {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = true)
    (l : Ordered.Offers) (Yfin : Finset ℤ) (hYne : Yfin.Nonempty) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ y ∈ Yfin,
      PriceSample.dA n b s hor l y =
        max (PriceSample.dA n b u hor l y)
          ((if y = a then ((1 : ℝ) : WithBot ℝ)
            else if y = a - 1 ∨ y = a + 1 then ((0 : ℝ) : WithBot ℝ)
            else ⊥) + PriceSample.dA n b u hor l a) := by
  obtain ⟨s_lo, hsu, hbody⟩ := exists_dA_dJ_jump_below hn hex hu0 huh hra l Yfin hYne
  refine ⟨s_lo, hsu, fun s hs y hy => ?_⟩
  obtain ⟨hdA, -⟩ := hbody s hs y hy
  rw [hdA, bridgeAt_E_of_mark hmark y]

lemma dJ_jump_E_of_mark {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = true)
    (l : Ordered.Offers) (Yfin : Finset ℤ) (hYne : Yfin.Nonempty) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ y ∈ Yfin,
      PriceSample.dJ n b s hor l y =
        max (PriceSample.dJ n b u hor l y)
          ((if y = a then ((1 : ℝ) : WithBot ℝ)
            else if y = a - 1 ∨ y = a + 1 then ((0 : ℝ) : WithBot ℝ)
            else ⊥) + PriceSample.dJ n b u hor l a) := by
  obtain ⟨s_lo, hsu, hbody⟩ := exists_dA_dJ_jump_below hn hex hu0 huh hra l Yfin hYne
  refine ⟨s_lo, hsu, fun s hs y hy => ?_⟩
  obtain ⟨-, hdJ⟩ := hbody s hs y hy
  rw [hdJ, bridgeAt_E_of_mark hmark y]

lemma dA_dJ_eq_far_E_at {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = true)
    (l : Ordered.Offers) {y : ℤ}
    (hy_far : y ≠ a ∧ y ≠ a - 1 ∧ y ≠ a + 1) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      (PriceSample.dA n b s hor l y = PriceSample.dA n b u hor l y) ∧
      (PriceSample.dJ n b s hor l y = PriceSample.dJ n b u hor l y) := by
  classical
  set Yfin : Finset ℤ := {y, a - 1, a, a + 1} with hYfin
  have hYne : Yfin.Nonempty := ⟨y, by simp [hYfin]⟩
  obtain ⟨s_lo, hsu, hbody⟩ := exists_dA_dJ_jump_below hn hex hu0 huh hra l Yfin hYne
  refine ⟨s_lo, hsu, fun s hs => ?_⟩
  have hyY : y ∈ Yfin := by simp [hYfin]
  obtain ⟨hdA, hdJ⟩ := hbody s hs y hyY
  have hb : bridgeAt n b u a y = ⊥ := by
    rw [bridgeAt_E_of_mark hmark y, ite_eq_right hy_far.1,
      ite_eq_right (by tauto)]
  constructor
  · rw [hdA, hb, WithBot.bot_add, max_eq_left (bot_le : (⊥ : WithBot ℝ) ≤ PriceSample.dA n b u hor l y)]
  · rw [hdJ, hb, WithBot.bot_add, max_eq_left (bot_le : (⊥ : WithBot ℝ) ≤ PriceSample.dJ n b u hor l y)]

end TetrominoDeposition.Exchange.PriceIdentity
