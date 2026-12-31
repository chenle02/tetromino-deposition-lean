/-
Le Chen. Cell reader facts, ahead start monotonicity and cut_max in pval form.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeUpdate
public import TetrominoDeposition.Cell.EndpointSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma cell_zero_mem (e : Bool) : (0 : ℤ) ∈ readers (cell e) := by
  rw [(cell_rule e).2.1]
  cases e <;> simp

lemma cell_weight_zero (e : Bool) : weight (cell e) 0 0 = 1 := by
  have hw := (cell_rule e).2.2.1 0 (cell_zero_mem e)
  simpa using hw

lemma ahead_mono_start {n : Counts} {t : Time} {J C : Finset ℤ} {k : ℕ} {x : ℤ}
    {s₁ s₂ : Time} (hs : s₁ ≤ s₂) (h : ahead n t J C k x s₂) : ahead n t J C k x s₁ := by
  induction k generalizing x s₁ s₂ with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u, hu, c, hc, hf, j, hj, tail⟩ := h
    have hu' : u ∈ Ioc s₁ t := ⟨lt_of_le_of_lt hs hu.1, hu.2⟩
    exact ⟨u, hu', c, hc, hf, j, hj, ih (le_refl u) tail⟩

lemma route_len_le_input_of_exactDepth {n : Counts} {bM : Marks} {s t : Time}
    {y x : ℤ} {cs : List ℤ} {q : ℤ} (hex : exactDepth n) (hst : s ≤ t)
    (hR : Route n bM s y (Ioc s t) cs x q) :
    cs.length ≤ extent (seek .input n outputs inputs s t x) :=
  (hex .input outputs inputs s t hst x cs.length).mp
    (route_search (all_fit bM) hR .input)

lemma length_le_ref_of_route {n : Counts} {bM : Marks} {s_ref u s : Time}
    {y x : ℤ} {cs : List ℤ} {q : ℤ} (hex : exactDepth n)
    (hst : s ≤ u) (hs_ref : s_ref ≤ s)
    (hR : Route n bM s y (Ioc s u) cs x q) :
    cs.length ≤ extent (seek .input n outputs inputs s_ref u x) :=
  (hex .input outputs inputs s_ref u (le_trans hs_ref hst) x cs.length).mp
    (ahead_mono_start hs_ref (route_search (all_fit bM) hR .input))

lemma pval_cut_max_isGreatest {n : Counts} {b : Bits} (hn : good n)
    {s r t : Time} {x y : ℤ} (hsr : s ≤ r) (hrt : r ≤ t) :
    IsGreatest (Set.range (fun z : ℤ =>
      PriceSample.pval n b s r x z + PriceSample.pval n b r t z y))
      (PriceSample.pval n b s t x y) := by
  have hc := cut_max (b := marks b) (s := s) (r := r) (t := t) hn hsr hrt (x := x) (y := y)
  constructor
  · obtain ⟨z₀, hz₀⟩ := hc.1
    dsimp only at hz₀
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
      ← pval_map_add, hz₀]
  · intro w hw
    obtain ⟨z, rfl⟩ := hw
    dsimp only
    rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
      ← pval_map_add]
    exact wbMapInt_le (hc.2 (Set.mem_range_self z))

end TetrominoDeposition.Exchange.PriceIdentity
