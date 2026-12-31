/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridExpenses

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

lemma grid_position (hd : exactDepth n) (hI : GridInputs v a b ν R D h B s j f)
    (ho : optimalPieces n m b (gridTime s j) s j sites gains)
    (hl : lowerGrid n m v b h B s j) (ht : prefixTests n m v ν R D h B s j f) :
    ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i, |p| ≤ R^4*D := by
  obtain ⟨Z,hz,hpos,hmin⟩ := least_grid_bound hd m (gridTime s j) ν s sites gains j
  have hr : 1 ≤ R := by linarith only [hI.large,hI.ratio]
  let E := spatialAllowance B h R D Z
  have he : B*h ≤ E := allowance_ge hI.large hI.height hr hI.baseWidth hz
  have hu := grid_expenses hI ho hl (fun i hi w hw => ht i hi w hw Z hz) hpos he
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hu
  have hc := grid_chain (gridPoint (gridTime s j) ν s sites)
    (fun i hi => grid_first ho hi ν) h₃
  simp only [grid_end ho,abs_zero,add_zero] at hc
  have h₄ := hmin _ (Finset.sum_nonneg (fun i hi => h₁ i (Finset.mem_range.mp hi))) hc
  have h₅ := absorb_radii hI.large hI.ratio hI.count hI.baseWidth hI.widthLo
    hI.widthHi hI.height hz (h₄.trans h₂)
  exact fun i hi p hp => (hpos i hi p hp).trans h₅

end Chord

end TetrominoDeposition.Cell
