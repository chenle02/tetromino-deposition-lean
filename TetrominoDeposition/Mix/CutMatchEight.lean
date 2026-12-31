/-
Le Chen. A part of the proof: `Exchange/MatchEight` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchEight
public import TetrominoDeposition.Mix.CutMatchChangesTarget
public import TetrominoDeposition.Exchange.MatchChangesTarget
public import TetrominoDeposition.Exchange.MatchCompare
public import TetrominoDeposition.Shells.Variables.PathMatch
public import TetrominoDeposition.Cell.CombineLaws

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Shells Shells.Variables Shells.Lines
open Cell (AxisZ Tag)
open Diameter (Region)

/-- A crossing of a strip reads the launches of the strip only. -/
theorem follows_same {S : Spans} {v a r d e s : ℝ} {l : Datum} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (H : Follows S v a r d e s l X) :
    Follows S v a r d e s l Y := by
  obtain ⟨p,hp,hr⟩ := H
  exact ⟨p,persist hp fun t h1 h2 e => h t ⟨time_mono h1,time_mono h2⟩ _,hr⟩

/-- So does the bound for the segments in a strip. -/
theorem single_same {S : Spans} {v a r d e s H : ℝ} {k : ℕ} {l : Fin k → Datum}
    {N N' : Set (ℝ × Tag)} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (hN : N' ⊆ N)
    (K : Single S v a r d e s H l N X) : Single S v a r d e s H l N' Y := by
  intro p hp h1 h2 ⟨q,hq,hu⟩ hc
  refine K p (persist (a := p.first) (b := p.last) ⟨hp,rfl,rfl⟩ fun t k1 k2 e => ?_).1 h1 h2
    ⟨q,hN hq,hu⟩ hc
  exact (h t ⟨time_mono (h1.trans k1),time_mono (k2.trans h2)⟩ _).symm

section Four

variable {V : Fin 4 → Type} [∀ i, MeasurableSpace (V i)]

variable {Q : Fin 4 → Region} {pts : ∀ i, Exchange.Clock → V i → Set (ℝ × Tag)}
  {c : ∀ i, Exchange.Clock → V i → Exchange.Clock}

variable {ρ : ∀ i, Measure (V i)} [∀ i, IsProbabilityMeasure (ρ i)]

instance : IsProbabilityMeasure (quad ρ) := by unfold quad; infer_instance

end Four

section Density

variable {X V V' : Type*} [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace V']
  {θ : Measure X} [IsProbabilityMeasure θ] {ρ : Measure V} [IsProbabilityMeasure ρ]
  {ρ' : Measure V'} [IsProbabilityMeasure ρ'] {K K' : ℝ≥0∞}

end Density

end TetrominoDeposition.Mix.CutMatching
