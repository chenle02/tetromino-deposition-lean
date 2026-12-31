/-
Le Chen. Sequential exclusion process with fair coins from the flat start, definitions only.
The declarations are copied unchanged, with their names, from the package airy1-gumbel-lean by
Le Chen (Apache-2.0) at commit 3ede111e, file FddMeasure/FlatTasep.lean.
See Airy1GumbelContrib/LICENSE and Airy1GumbelContrib/NOTICE.md.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AiryFdd

/-- Position of a particle after updating the particles to its right and then the particle itself. -/
def seqTasepAt {m : ℕ} (x : Fin m → ℤ) (coin : Fin m → Bool) :
    (k : ℕ) → k < m → ℤ
  | 0, h => if coin ⟨0, h⟩ then x ⟨0, h⟩ + 1 else x ⟨0, h⟩
  | k + 1, h =>
    if coin ⟨k + 1, h⟩ = true ∧ x ⟨k + 1, h⟩ + 1 < seqTasepAt x coin k (by omega) then
      x ⟨k + 1, h⟩ + 1
    else x ⟨k + 1, h⟩

/-- One backward sequential TASEP update (Borodin–Ferrari–Prähofer 2007, Section 2).
In increasing index order, a successful coin moves its particle one site right when that target
is empty after updating its right neighbour. The rightmost particle has no blocking neighbour. -/
def seqTasepStep {m : ℕ} (x : Fin m → ℤ) (coin : Fin m → Bool) : Fin m → ℤ :=
  fun i => seqTasepAt x coin i.1 i.2

/-- Iterate backward sequential updates in the order of the `N` rows of independent fair coins. -/
def runSeqTasep {m N : ℕ} (y : Fin m → ℤ)
    (coin : Fin N → Fin m → Bool) : Fin m → ℤ :=
  match N with
  | 0 => y
  | n + 1 => seqTasepStep (runSeqTasep y (fun i : Fin n => coin i.castSucc)) (coin (Fin.last n))

/-- The finite trajectory law, a sum of Dirac masses over the coin arrays.
Each array has weight `2⁻¹` to the power `N * m`. -/
noncomputable def finiteSeqLaw {m : ℕ} (N : ℕ) (y : Fin m → ℤ) :
    Measure (Fin m → ℤ) :=
  ∑ coin : Fin N → Fin m → Bool, ((2 : ℝ≥0∞)⁻¹ ^ (N * m)) • Measure.dirac (runSeqTasep y coin)

/-- A sufficient number of predecessor labels to include at the front of a finite window. -/
def tasepFrontMargin (N : ℕ) : ℕ := N * (N + 1) / 2

/-- Restrict a contiguous particle window starting at label `lo` to the requested labels `J`. -/
def localPosMap {m : ℕ} (lo : ℤ) (J : Finset ℤ) (hlo : ∀ j : J, lo ≤ j.1)
    (hhi : ∀ j : J, j.1 < lo + (m : ℤ)) (y : Fin m → ℤ) : J → ℤ :=
  fun j => y ⟨(j.1 - lo).toNat, by have := hlo j; have := hhi j; omega⟩

/-- Initially there is one particle every two sites, with label one at the origin. -/
def flatInitial (n : ℤ) : ℤ := -2 * (n - 1)

/-- Pick the front of a finite window containing the requested labels and their predecessors. -/
def flatWindowFront (N : ℕ) (J : Finset ℤ) : ℤ :=
  if h : J.Nonempty then J.min' h - (tasepFrontMargin N : ℤ) else 0

/-- The chosen window ends at the largest requested label. -/
def flatWindowSize (N : ℕ) (J : Finset ℤ) : ℕ :=
  if h : J.Nonempty then (J.max' h - flatWindowFront N J + 1).toNat else 0

theorem flatWindowFront_le (N : ℕ) (J : Finset ℤ) (j : J) :
    flatWindowFront N J + (tasepFrontMargin N : ℤ) ≤ j.1 := by
  have h : J.Nonempty := ⟨j.1, j.2⟩
  simpa [flatWindowFront, h] using J.min'_le j.1 j.2

theorem flatWindowSize_gt (N : ℕ) (J : Finset ℤ) (j : J) :
    j.1 < flatWindowFront N J + (flatWindowSize N J : ℤ) := by
  have h : J.Nonempty := ⟨j.1, j.2⟩
  have hp := J.le_max' j.1 j.2
  have hl := flatWindowFront_le N J j
  simp only [flatWindowSize, dite_eq_left h]
  omega

/-- The flat-initial law at the requested labels, obtained from a finite contiguous window
with at least `tasepFrontMargin N` extra labels at the front. The window coupling proves
independence from the particular choice of such a window. -/
noncomputable def flatPosLaw (N : ℕ) (J : Finset ℤ) : Measure (J → ℤ) :=
  (finiteSeqLaw (m := flatWindowSize N J) N
      (fun i => flatInitial (flatWindowFront N J + (i.1 : ℤ)))).map
    (localPosMap (flatWindowFront N J) J
      (fun j => (le_add_of_nonneg_right (by positivity)).trans (flatWindowFront_le N J j))
      (flatWindowSize_gt N J))

end AiryFdd
