/-
Le Chen. Coalescence of posA and posJ below a meeting cut on good clocks,
the strict order at the horizon, and uniqueness/ring facts on ringTimesSet.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.SelPosStep
public import TetrominoDeposition.Exchange.PriceIdentity.WinExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable Speed.AffineTails

lemma posA_posJ_lt_at_hor {n : Counts} {b : Bits} (hn : good n) (hor : Time)
    (l : Ordered.Offers) (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    PriceSample.posA n b hor l hor < PriceSample.posJ n b hor l hor := by
  obtain ⟨k₀, hk₀, heq⟩ := exists_maxIdx_selPos_eq_posA hn (le_refl hor) l
  have hposJ : PriceSample.posJ n b hor l hor = selPos n b hor hor l.j :=
    posJ_eq_selPos_j hn le_rfl l
  rw [heq.symm, selPos_at_hor hn hor (l.site k₀)] at *
  rw [hposJ, selPos_at_hor hn hor l.j]
  exact hlj k₀

lemma posA_posJ_eq_below {n : Counts} {b : Bits} (hn : good n) {hor r s : Time}
    (hsr : s ≤ r) (hrh : r ≤ hor) (l : Ordered.Offers)
    (hlj : ∀ k : Fin l.size, l.site k < l.j)
    (hmeet : PriceSample.posA n b hor l r = PriceSample.posJ n b hor l r) :
    PriceSample.posA n b hor l s = PriceSample.posJ n b hor l s := by
  obtain ⟨k₀, hk₀, heq_k⟩ := exists_maxIdx_selPos_eq_posA hn hrh l
  have hposJr : PriceSample.posJ n b hor l r = selPos n b hor r l.j :=
    posJ_eq_selPos_j hn hrh l
  have hs_sel : selPos n b hor r (l.site k₀) = selPos n b hor r l.j := by
    rw [heq_k]
    exact hmeet.trans hposJr
  have hbelow := selPos_coalesce_below hn hsr hrh hs_sel
  have hsh : s ≤ hor := hsr.trans hrh
  have hposJs : PriceSample.posJ n b hor l s = selPos n b hor s l.j :=
    posJ_eq_selPos_j hn hsh l
  have hleA := selPos_site_le_posA hn hsh l hk₀
  have hleJ : PriceSample.posJ n b hor l s ≤ PriceSample.posA n b hor l s := by
    rw [hposJs, ← hbelow]
    exact hleA
  exact le_antisymm (posA_le_posJ hn hsh l hlj) hleJ

lemma ring_unique_site {n : Counts} (hreg : regular n) {a a' : ℤ} {u : Time}
    (ha : ring n a u) (ha' : ring n a' u) : a = a' := by
  by_contra hne
  have hEq : n a u = leftLim (n a) u :=
    ((hreg a').2.2.2.2 u ha').2 a (by intro h; exact hne (h ▸ rfl))
  exact (ne_of_lt ha.2) hEq.symm

lemma ringTimesSet_bounds {n : Counts} {hor : Time} {J : Finset ℤ} {r : ℝ}
    (hr : r ∈ ringTimesSet n hor J) :
    0 < r ∧ r ≤ (hor : ℝ) ∧ ∃ a₀ : ℤ, ring n a₀ (Real.toNNReal r) := by
  obtain ⟨v, hv, hv_eq⟩ := hr
  obtain ⟨hvle, a₀, -, hring⟩ := hv
  have hveq : (v : ℝ) = r := hv_eq
  have hpos : (0 : ℝ) < (v : ℝ) := by
    have h0 : (0 : Time) < v := hring.1
    exact_mod_cast h0
  have hcoe : Real.toNNReal r = v := by
    rw [← hveq]
    exact Real.toNNReal_coe
  refine ⟨?_, ?_, ⟨a₀, ?_⟩⟩
  · rw [← hveq]; exact hpos
  · rw [← hveq]; exact_mod_cast hvle
  · rw [hcoe]; exact hring

lemma posEq_iff_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    (PriceSample.posA n b hor l s₁ = PriceSample.posJ n b hor l s₁ ↔
      PriceSample.posA n b hor l s₂ = PriceSample.posJ n b hor l s₂) := by
  have hs1 : s₁ ≤ hor := hs12.trans hs2
  obtain ⟨hA, hJ⟩ := posA_posJ_eq_between hn hs1 hs12 hs2 l hno
  rw [hA, hJ]

end TetrominoDeposition.Exchange.PriceIdentity
