/-
Le Chen. Applying the association theorem to the covering intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallCover
public import TetrominoDeposition.Cell.AssociationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {D d ρ a b : ℝ} {n : ℕ} {t : Time}

lemma product_bound (hc : MarkedClocks α P N M)
    (hd : 0 < d) (hD : 1 ≤ D) (hn : 1 ≤ n) (h : d*b^2 ≤ 2*(n:ℝ)) (hρ : 0 < ρ)
    (hl : ∀ y, ρ ≤ P.real {ω | fieldOf (N ω) (M ω) ∈ low t a (near n y)}) :
    ρ ^ (indices d D).card ≤ P.real {ω |
      ¬ Ring.Lift.onLine t (Ring.exitStarts 0 (D*b^2),0,0) a (N ω) (M ω)} := by
  let E := fun j : ↥(indices d D) => low t a (near n (j.val * n))
  have hs := (association α Ω P N M hc).2 _ false E
    (fun _ => low_meas _ _ _) (fun _ => low_down _ _ _ _ _ _)
  refine le_trans ?_ (hs.trans (real_event_le ?_))
  · rw [← Fintype.card_coe,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hρ.le) (fun j _ => hl (j.val * n))
  filter_upwards [search_event hc.1] with ω hw
  rintro hω ⟨i,p,hp,hv,ha⟩
  obtain ⟨j,hj⟩ := cover_index hd hD hn h hv.1
  have hwit := record (t := t) hw.1.1 (show Route (N ω) (marks (M ω)) 0 i (Ioc 0 t)
    p.1 p.2.1 p.2.2 from hp) (fun _ h _ => h.2)
  exact ha.not_ge (hω j i hj _ _ hwit)

end Shortfall

end TetrominoDeposition.Cell
