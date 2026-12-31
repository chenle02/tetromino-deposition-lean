/-
Le Chen. Transfer of confined connections in real bands to both rings. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConfinedLaw.Closure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Connections

open Graphical Confined Lift

private lemma integer_band (z r : ℝ) :
    {x : ℤ | |(x : ℝ) - z| ≤ r} = Icc ⌈z - r⌉ ⌊z + r⌋ := by
  ext x
  rw [mem_ofPred_eq,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h,g⟩
    exact ⟨by linarith,by linarith⟩

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

/-- The same local observations on the representatives read the ring word
and its duplication, so the two ring events agree almost everywhere. -/
lemma transfer (hα : 0 < (α : ℝ)) (hm : MarkedClocks α P N M)
    {s t : Time} (hst : s ≤ t) (z r R h : ℝ) :
    let I := {x : ℤ | |(x : ℝ) - z| ≤ r}
    let J := {x : ℤ | |(x : ℝ) - z| ≤ R}
    let F := {ω | joins I J h (traceLine (N ω) (M ω) s (Ioc s t))}
    NullMeasurableSet F P ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → InjOn (fun x : ℤ => (x : ZMod L)) J →
        let w := fun ω => (word L (N ω) (M ω) t).drop (total (sites L (N ω)) s)
        let G := {ω | joins I J h (traceRing (w ω))}
        let H := {ω | joins I J h (traceRing (doubled (w ω)))}
        MeasurableSet G ∧ MeasurableSet H ∧ P G = P F ∧ P H = P F ∧ G =ᵐ[P] H := by
  simp only [integer_band]
  obtain ⟨E,me,hl,hr⟩ := confinedLaw.{u} ⌈z - R⌉ ⌊z + R⌋ ⌈z - r⌉ ⌊z + r⌋ h s t hst
  constructor
  · have mx : Measurable (fun ω => localData (Icc ⌈z - R⌉ ⌊z + R⌋) s t id (N ω) (M ω)) :=
      (localData_meas _ s t id).comp (hm.1.1.prodMk hm.2.1)
    apply (mx me).nullMeasurableSet.congr
    filter_upwards [regular_ae hm.1] with ω hn
    exact hl _ _ hn
  · intro L _ hL hi
    obtain ⟨_,_,_,_,mg,mh,_,eg,eh,pg,ph⟩ :=
      ((hr L hL hi).2 α hα).2 Ω Ω P P N M N M hm hm
    exact ⟨mg,mh,pg.symm,ph.symm,eg.trans eh.symm⟩

end TetrominoDeposition.Ring.Connections
