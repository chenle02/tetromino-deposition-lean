/-
Le Chen. One insertion and the local input and output events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Requirements
public import TetrominoDeposition.Shells.Insertion.Target
public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Insertion (Reader Request Rule Admissible mass LocalChange FiniteChanges
  Origin changed uniforms)

def box (u y r W : ℝ) : Diameter.Region :=
  ⟨u,u+r,siteWindow y (4*W)⟩

/-- The origin has time u and site zero, with the actual integer
sites of the window used as offsets. The centre y may be real. -/
def source (u : ℝ) : Unit → Origin := fun _ => (u,0)

def single (q : Request) : Unit → Request := fun _ => q

/-- FiniteChanges at the singleton includes Correct and the output
density bound with reciprocal mass. The two events concern only
the original rectangle and the changed band, respectively. -/
def Change {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (v r B W m ξ K u y b L h : ℝ) : Prop :=
  ∃ (q : Request) (G H : Set AxisZ),
    q.band.span = b ∧ (q.band.sites : Set ℤ) = siteWindow y W ∧
    Admissible μ read q ∧ K⁻¹ ≤ (mass μ read q).toReal ∧
    LocalChange μ read q (k q) ∧ FiniteChanges P f μ read k (single q) ∧
    MeasurableSet G ∧ (box u y r W).Local (fun X => X ∈ G) ∧ 1-ξ ≤ μ.real G ∧
    Reads (Requirements v B W m u y b L h) H ∧
    (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H) ∧
    ∀ᵐ ω ∂P, f ω ∈ G →
      1/2 ≤ (uniforms Unit).real {s |
        changed read k (single q) (source u) Finset.univ (f ω,s) ∈ H}

end TetrominoDeposition.Shells.Common
