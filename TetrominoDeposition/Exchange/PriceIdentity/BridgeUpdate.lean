/-
Le Chen. Bridge pval on window (s,u] across one ring at u into an if formula,
using finite-site ring-freeness on (s,u) and the one-launch passage update.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PvalStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma route_empty_iff {n : Counts} {b : Bits} {s : Time} {y x q : ℤ} {cs : List ℤ} :
    Route n (marks b) s y (∅ : Set Time) cs x q ↔ cs = [] ∧ x = y ∧ q = 0 := by
  constructor
  · intro h
    cases h with
    | stop none => exact ⟨rfl, rfl, rfl⟩
    | step hu => exact (by simp at hu)
  · rintro ⟨rfl, rfl, rfl⟩
    exact .stop (by intro u hu; simp at hu)

lemma route_of_no_ring_out {n : Counts} {b : Bits} {s t : Time} {y x q : ℤ}
    {cs : List ℤ} (hno : ∀ v ∈ Ioc s t, ¬ ring n y v) :
    Route n (marks b) s y (Ioc s t) cs x q ↔
      Route n (marks b) s y (∅ : Set Time) cs x q := by
  apply PriceTable.DoubleRing.route_window_site
  intro v hr
  constructor
  · intro hv
    exact (hno v hv hr).elim
  · intro hv
    exact (by simp at hv)

lemma pval_of_no_ring_out {n : Counts} {b : Bits} {s t : Time} {x y : ℤ}
    (hno : ∀ v ∈ Ioc s t, ¬ ring n y v) :
    PriceSample.pval n b s t x y = if x = y then (0 : WithBot ℝ) else ⊥ := by
  have hw : weightsAt n (marks b) s t x y = (if x = y then ({0} : Set ℤ) else ∅) := by
    ext q
    have hiff : (∃ cs, Route n (marks b) s y (Ioc s t) cs x q) ↔
        (∃ cs, Route n (marks b) s y (∅ : Set Time) cs x q) :=
      exists_congr (fun cs => route_of_no_ring_out (b := b) hno)
    simp only [weightsAt, Set.mem_ofPred_eq]
    rw [hiff]
    simp only [route_empty_iff]
    by_cases hxy : x = y <;> simp [hxy]
  have hp : passage n (marks b) s t x y =
      if x = y then ((0 : ℤ) : WithBot ℤ) else ⊥ := by
    unfold passage
    rw [hw]
    by_cases hxy : x = y <;> simp [hxy]
  rw [WbMeas.pval_eq_wbmap, hp]
  by_cases hxy : x = y <;> simp [hxy]

lemma pval_quiet_window_eq {n : Counts} {b : Bits} (_hreg : regular n)
    {s₀ u s s' : Time} (_hu0 : 0 < u) {F : Finset ℤ}
    (havoid : ∀ v, s₀ < v → v < u → ∀ a ∈ F, ¬ ring n a v)
    (hs0 : s₀ < s) (_hss' : s < s') (hs'u : s' < u) {x y : ℤ} (hyF : y ∈ F) :
    PriceSample.pval n b s s' x y = if x = y then (0 : WithBot ℝ) else ⊥ := by
  apply pval_of_no_ring_out
  intro v hv
  have hv0 : s₀ < v := lt_trans hs0 hv.1
  have hvu : v < u := lt_of_le_of_lt hv.2 hs'u
  exact havoid v hv0 hvu y hyF

/-- Bridge `pval` on `(s,u]` at the ring site `z` (`ring n z u`) into a single
offset test: value is `weight (w-z)` when `w - z` is a reader, `⊥` otherwise. -/
lemma pval_bridge_ring_site {n : Counts} {b : Bits} (hn : good n)
    {s₀ u s s' : Time} (hu0 : 0 < u) {F : Finset ℤ}
    (havoid : ∀ v, s₀ < v → v < u → ∀ a ∈ F, ¬ ring n a v)
    (hs0 : s₀ < s) (hss' : s < s') (hs'u : s' < u) {w z : ℤ}
    (hr : ring n z u)
    (hFc : ∀ c ∈ readers (cell (b (z, leftLim (n z) u))), z + c ∈ F) :
    PriceSample.pval n b s u w z =
      (if (w - z) ∈ readers (cell (b (z, leftLim (n z) u)))
        then ((weight (cell (b (z, leftLim (n z) u))) 0 (w - z) : ℝ) : WithBot ℝ)
        else ⊥) := by
  classical
  have hsu : s < u := lt_trans hss' hs'u
  have hs'0 : s₀ < s' := lt_trans hs0 hss'
  have hpv := pval_Ioc_at_ring_eq (b := b) (x_in := w) hn hsu hr hss' hs'u hFc
    (fun v hv0 hvu a haF => havoid v (lt_trans hs'0 hv0) hvu a haF)
  rw [hpv]
  set R := readers (cell (b (z, leftLim (n z) u))) with hR
  set wt : ℤ → ℤ := fun c => weight (cell (b (z, leftLim (n z) u))) 0 c with hwt
  have hterm (c : ℤ) (hc : c ∈ R) : (((wt c : ℝ)) : WithBot ℝ) +
      PriceSample.pval n b s s' w (z + c) =
      (if w = z + c then ((wt c : ℝ) : WithBot ℝ) else ⊥) := by
    have hyF : z + c ∈ F := hFc c hc
    have hpq := pval_quiet_window_eq (b := b) (hn.1) hu0 havoid hs0 hss' hs'u (x := w) (y := z + c) hyF
    rw [hpq]
    by_cases hw : w = z + c
    · rw [ite_eq_left hw, ite_eq_left hw, add_zero]
    · rw [ite_eq_right hw, ite_eq_right hw, WithBot.add_bot]
  apply le_antisymm
  · apply Finset.sup_le
    intro c hc
    rw [hterm c hc]
    by_cases hw : w = z + c
    · rw [ite_eq_left hw]
      have hwz : w - z = c := by omega
      rw [ite_eq_left (show (w - z) ∈ R from hwz ▸ hc)]
      exact le_of_eq (by rw [hwz])
    · rw [ite_eq_right hw]
      exact bot_le
  · by_cases hmem : (w - z) ∈ R
    · rw [ite_eq_left hmem]
      have hc0 := hmem
      have hval := hterm (w - z) hc0
      have hw_eq : w = z + (w - z) := by omega
      rw [ite_eq_left hw_eq] at hval
      rw [← hval]
      exact Finset.le_sup (f := fun c =>
        ((wt c : ℝ) : WithBot ℝ) + PriceSample.pval n b s s' w (z + c)) hmem
    · rw [ite_eq_right hmem]
      exact bot_le

end TetrominoDeposition.Exchange.PriceIdentity
