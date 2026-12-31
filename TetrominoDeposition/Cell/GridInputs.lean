/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridAbsorb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

/-- Deterministic parameters needed once the upper and lower tests
hold. D is the width at T and h the height at s. -/
structure GridInputs (v : ℝ → ℝ) (a b ν R D h B : ℝ) (s : Time)
    (j : ℕ) (f : Finset ℝ) : Prop where
  convex : ConvexOn ℝ univ v
  even : ∀ x, v (-x) = v x
  slope : |b| < a
  time : 0 < (s:ℝ)
  support : supportedAt v b ν
  tests : RangeTests v a b s h R f
  height : 0 < h
  large : 1 ≤ B
  ratio : 1000*B ≤ R
  count : (j:ℝ) ≤ 2*R
  baseWidth : 0 < D
  widthLo : 1 ≤ width v a s b h
  widthHi : width v a s b h ≤ 2*D

def prefixTests (n : Counts) (m : Marks) (v : ℝ → ℝ)
    (ν R D h B : ℝ) (s : Time) (j : ℕ) (f : Finset ℝ) :=
  ∀ i < j, ∀ w ∈ f, ∀ Z : ℝ, 0 ≤ Z →
    partTest n m v (gridTime s j) ν Z w (spatialAllowance B h R D Z)
      (gridTime s i) (gridTime s i+s)

def lowerGrid (n : Counts) (m : Marks) (v : ℝ → ℝ) (b h B : ℝ) (s : Time) (j : ℕ) :=
  ((gridTime s j):ℝ)*v b ≤
    lineScore n m 0 (initialWindow (gridTime s j)) .output b+j*(B*h)

lemma grid_radius (hI : GridInputs v a b ν R D h B s j f) (ht : ∀ w ∈ f,
    partTest n m v d ν Z w E (gridTime s i) (gridTime s i+s))
    (ho : optimalPieces n m b d s j sites gains) (hi : i < j)
    (hz : ∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ Z)
    (he : 0 ≤ E) (hp : p ∈ gridSet n m d ν s sites gains i) :
    |p-gridPoint d ν s sites (i+1)| ≤
      rangeRadius (width v a s b h) (pieceError v b E s (sites i) (sites (i+1)) (gains i)) h := by
  unfold gridPoint
  unfold gridSet at hp
  rw [grid_succ] at hp ⊢
  exact piece_radius hI.convex hI.even hI.slope hI.time hI.height
    (by linarith only [hI.large,hI.ratio]) hI.support hI.tests ht he (grid_weight ho hi)
    (grid_inside hi hz) hp

end Chord

end TetrominoDeposition.Cell
