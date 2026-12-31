/-
Le Chen. No launches at a fixed cut of the sampled axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShiftTarget
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Shells.AxisShift

open Graphical (Counts regular regular_ae ring)

/-- Intersect over all sites on each original clock space. This avoids
a measurability assumption on the set of regular records in storage. -/
lemma quiet_pair {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) (a : ℝ) :
    let f := Prod.map (Cell.stored N B) (Cell.stored N B)
    ∀ᵐ w ∂P.prod P, RegularAxis (f w) ∧ ∀ z, ¬ Launch (f w) a z := by
  have hq : ∀ᵐ ω ∂P, ∀ i, ¬ ring (N ω) i (|a|).toNNReal :=
    ae_all_iff.mpr fun i => Cell.quiet_at h.1 i _
  have hall := (regular_ae h.1).and hq
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := P)).ae hall
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := P)).ae hall
  intro f
  filter_upwards [h₁,h₂] with w hp hm
  refine ⟨⟨N w.1,N w.2,B w.1,B w.2,hp.1,hm.1,rfl⟩,?_⟩
  rintro ⟨i,e⟩ hj
  change Launch (Cell.storeField (Cell.fieldOf (N w.1) (B w.1)),
    Cell.storeField (Cell.fieldOf (N w.2) (B w.2))) a (i,e) at hj
  by_cases ha : 0 < a
  · simp only [Launch,ite_eq_left ha,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] at hj
    exact hp.2 i ((Cell.stream_ring hp.1 (B w.1) e).mp hj).1
  · simp only [Launch,ite_eq_right ha,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] at hj
    exact hm.2 i ((Cell.stream_ring hm.1 (B w.2) e).mp hj).1

end TetrominoDeposition.Shells.AxisShift
