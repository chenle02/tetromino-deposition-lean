/-
Le Chen. Route and passage windows (s,u] and (s,u) at a launch time u.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.UnshiftedMax
public import TetrominoDeposition.Exchange.PriceTable.DoubleRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma route_Ioc_iff_Ioo_of_not_ring {n : Counts} {b : Bits} {s u : Time} {y : ℤ}
    (hnu : ¬ ring n y u) {cs : List ℤ} {x q : ℤ} :
    Route n (marks b) s y (Ioc s u) cs x q ↔
      Route n (marks b) s y (Ioo s u) cs x q := by
  apply PriceTable.DoubleRing.route_window_site
  intro v hr
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases lt_or_eq_of_le h2 with hlt | heq
    · exact hlt
    · subst heq
      exact absurd hr hnu
  · rintro ⟨h1, h2⟩
    exact ⟨h1, le_of_lt h2⟩

lemma route_Ioc_at_ring {n : Counts} {b : Bits} {s u : Time} {a : ℤ}
    (hsu : s < u) (hr : ring n a u) {cs : List ℤ} {x q : ℤ} :
    Route n (marks b) s a (Ioc s u) cs x q ↔
      ∃ c ∈ readers (cell (b (a, leftLim (n a) u))), ∃ rest k,
        cs = c :: rest ∧ q = weight (cell (b (a, leftLim (n a) u))) 0 c + k ∧
          Route n (marks b) s (a + c) (Ioo s u) rest x k := by
  rw [PriceTable.DoubleRing.route_first]
  constructor
  · rintro (⟨hno, -, -, -⟩ | ⟨v, hv, hrv, hlast, c, hc, rest, k, hcs, hq, htail⟩)
    · exact ((hno u ⟨hsu, le_rfl⟩) hr).elim
    · have hvu : v = u := by
        have hle : v ≤ u := hv.2
        have hge : u ≤ v := hlast u ⟨hsu, le_rfl⟩ hr
        exact le_antisymm hle hge
      subst v
      exact ⟨c, hc, rest, k, hcs, hq, htail⟩
  · rintro ⟨c, hc, rest, k, rfl, hq, htail⟩
    refine Or.inr ⟨u, ⟨hsu, le_rfl⟩, hr, ?_, c, hc, rest, k, rfl, hq, htail⟩
    intro v' hv' hr'
    exact hv'.2

end TetrominoDeposition.Exchange.PriceIdentity
