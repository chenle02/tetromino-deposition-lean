/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridInputs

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

def errorList (v : ℝ → ℝ) (b E : ℝ) (s : Time) (sites gains : ℕ → ℤ) (i : ℕ) :=
  pieceError v b E s (sites i) (sites (i+1)) (gains i)

def radiusList (D h : ℝ) (err : ℕ → ℝ) (i : ℕ) := rangeRadius D (err i) h

lemma grid_expenses (hI : GridInputs v a b ν R D h B s j f)
    (ho : optimalPieces n m b (gridTime s j) s j sites gains)
    (hl : lowerGrid n m v b h B s j)
    (ht : ∀ i < j, ∀ w ∈ f, partTest n m v (gridTime s j) ν Z w E (gridTime s i) (gridTime s i+s))
    (hz : ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i, |p| ≤ Z)
    (he : B*h ≤ E) :
    let err := errorList v b E s sites gains
    let rad := radiusList (width v a s b h) h err
    (∀ i < j, 0 ≤ err i) ∧ (∑ i ∈ Finset.range j, err i) ≤ 3*j*E ∧
    (∀ i < j, 0 ≤ rad i) ∧ (∑ i ∈ Finset.range j, rad i) ≤ 8*j*(E/h)*width v a s b h ∧
    ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i,
      |p-gridPoint (gridTime s j) ν s sites (i+1)| ≤ rad i := by
  intro err rad
  have he' := (le_mul_of_one_le_left hI.height.le hI.large).trans he
  have he₀ := hI.height.le.trans he'
  have h₁ (i) (hi : i < j) : 0 ≤ err i :=
    he₀.trans (whole_piece (ht i hi) hI.tests.own (grid_weight ho hi) (grid_inside hi hz)).1
  have h₂ : (∑ i ∈ Finset.range j, err i) ≤ 3*j*E :=
    sum_piece_errors ho (le_trans hl
      (add_le_add_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)) _))
  refine ⟨h₁,h₂,fun i hi => radius_nonneg (zero_lt_one.trans_le hI.widthLo)
    (h₁ i hi) hI.height,sum_piece_radii hI.widthLo hI.height he' h₂,?_⟩
  exact fun i hi _ hp => grid_radius hI (ht i hi) ho hi hz he₀ hp

end Chord

end TetrominoDeposition.Cell
