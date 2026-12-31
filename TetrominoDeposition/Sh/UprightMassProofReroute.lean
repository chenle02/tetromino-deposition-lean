/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. The common site precedes every late
cut, whose site is retained. Exterior restriction argument adapted from
Exchange.LateCut.rerouted. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSlab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

lemma reroute (h : Moves m H Y) (hh : 0 < (H:ℝ))
    (hT : ∀ q, Trace.Near Y 0 H (ticket l) β q → Trace.Reroute H Y q y)
    (hp : contender m (pre H) (pre 0) (ticket l) s p) (hs : s ≤ β) (h1 : H/2 ≤ t)
    (h2 : t ≤ H) :
    ∃ q, path m (pre H) (pre 0) q ∧ q.start = p.start ∧ pay p ≤ pay q ∧
      q.site (pre (middle H)) = y ∧
      q.site (before (-(H-t))) = p.site (before (-(H-t))) := by
  have hw := whole.mpr hp.1
  obtain ⟨-,a,M,ha,hM,hb⟩ := hp
  obtain ⟨q',hq',hst,-,hr,hy,-,he⟩ := hT _ ((near_iff h hw).mpr
    ⟨whole.mp hw, a,M,ha,hM,hb.trans hs⟩)
  obtain ⟨q,hq,rfl⟩ := from_slab h hq'
  refine ⟨q,whole.mp hq,hst.symm,?_,?_,?_⟩
  · simpa only [toSlab_pay] using hr
  · rwa [← centre_eq,toSlab_site] at hy
  have hm : moveLayer (H:ℝ) (before (-(H-t))) = before t := by
    rw [Exchange.moveLayer_before]; congr 1; ring
  have ha : after (0.49*(H:ℝ)) ≤ before t :=
    (PassageAgreement.after_le_before).mpr (by linarith)
  have hb : before t ≤ after (H:ℝ) := by
    rw [before,after,Prod.Lex.toLex_le_toLex]
    rcases h2.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,Fin.zero_le _⟩
  have h0 : before (0:ℝ) ≤ after (0.49*(H:ℝ)) := by
    rw [before,after,Prod.Lex.toLex_le_toLex]
    exact .inl (by positivity)
  have cutS {g : History} (hg : Whole m full H g) :
      ((toSlab H g).restrict (after (0.49*(H:ℝ))) (after H)).site (before t) =
        (toSlab H g).site (before t) := by
    obtain ⟨hv,hf,hl⟩ := on_slab h hg
    refine ((CuttingPlanarity.cutting Y).1 _ none hv _ _ (.inr (.inl rfl))
      (.inr (.inl rfl)) ⟨by rw [hf]; exact h0,ha.trans hb,?_⟩).2 _ ⟨ha,hb⟩
    rw [hl,zero_add]
  rw [← toSlab_site (hor := H) (p := q),← toSlab_site (hor := H) (p := p),hm,
    ← cutS hq,← cutS hw,he]

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
