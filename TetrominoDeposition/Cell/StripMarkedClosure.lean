/-
Le Chen. Marked list and hit estimates on the original film. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedParent
public import TetrominoDeposition.Cell.StripMarkedGrid
public import TetrominoDeposition.Cell.StripHitsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripMarked

theorem stripMarked : StripMarked := by
  filter_upwards [budgets] with H hb A R j n W L K T s l S w₀ w₁ C₀ C π
    hn hs ht hS hw hW hL hK hC hc hπ t h a B α ρ _ hρ v r u ν U Φ hu hμ hv hΦ
    p w Z hp hf hz D E F M d Y Hit e
  have ha : 1 ≤ A := hb.1
  have hW' : 0 < W := by exact_mod_cast hw.trans_le hW
  have hmax := hb.2 n L K S hn hS hL hK
  have q (i : Fin j) := parent hρ (t i) hmax ha hS hs hW' hΦ (p i) (w i) (Z i)
    (hp i) (hf i) (hz i)
  have hm (i : Fin j) (k : Fin n) (x : ℤ) : NullMeasurableSet (E i k x) ρ :=
    (visits_meas T (a i k) l u ν W x).nullMeasurableSet
  have hh := stripHits Film ρ j n K A C π ha hC hπ U F E M hu hμ
    (fun i => ⟨(q i).2.1,(q i).1.1,(q i).1.2,
      fun k x _ => ⟨hm i k x,(((q i).2.2 k).1 x).1⟩⟩) (by
        filter_upwards [film_ready hρ,hv] with f hready hpart hU
        exact allowances hs ht hw hW ha hc hready (hpart hU))
  exact ⟨fun i => (q i).1,fun i => ⟨(q i).2.1,fun k =>
    ⟨fun x _ => ⟨hm i k x,(((q i).2.2 k).1 x).2⟩,hh.1 i k,((q i).2.2 k).2⟩⟩,hh.2⟩

end TetrominoDeposition.Cell
