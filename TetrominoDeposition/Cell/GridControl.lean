/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridPosition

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

lemma control_grid (hd : exactDepth n) (hI : GridInputs v a b ν R D h B s j f)
    (hl : lowerGrid n m v b h B s j) (ht : prefixTests n m v ν R D h B s j f)
    (hC : 33*B ≤ C*A) :
    partitionControl n m v a b ν C A R h (width v a s b h) D (gridTime s j) s j := by
  intro sites gains ho
  have hr : 1 ≤ R := by linarith only [hI.large,hI.ratio]
  have hd' := hI.baseWidth
  have hpos := grid_position hd hI ho hl ht
  let E := spatialAllowance B h R D (R^4*D)
  have he : B*h ≤ E := allowance_ge hI.large hI.height hr hd' (by positivity)
  have he' : E ≤ 2*B*h := allowance_le hI.large hI.height hr hd' le_rfl
  have he₁ := (le_mul_of_one_le_left hI.height.le hI.large).trans he
  have ht' (i) (hi : i < j) (w) (hw : w ∈ f) := ht i hi w hw (R^4*D) (by positivity)
  let err := errorList v b E s sites gains
  let rad := radiusList (width v a s b h) h err
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := grid_expenses hI ho hl ht' hpos he
  refine ⟨fun i => 2*rad i,(total_diameters (zero_lt_one.trans_le hI.widthLo)
    hI.height hI.large he' h₄).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)),?_⟩
  intro i hi Z I
  have hn : 0 ≤ rad i := h₃ i hi
  refine ⟨by change 0 ≤ 2*rad i; positivity,hpos i hi,
    fun p hp q hq => grid_diameter _ _ _ _ (h₅ i hi p hp) (h₅ i hi q hq),?_⟩
  have ht₁ : err i ≤ 3*j*E :=
    (Finset.single_le_sum (f:=err) (fun l hl => h₁ _ (Finset.mem_range.mp hl))
      (Finset.mem_range.mpr hi)).trans h₂
  have hR := piece_allowance hI.large hI.ratio hI.count hI.height he₁ he' ht₁
  have h₆ := piece_loss hI.convex ((abs_nonneg b).trans_lt hI.slope) hI.height
    hI.tests (ht' i hi) (grid_weight ho hi) (grid_inside hi hpos) hR
  refine ⟨h₆.1,h₆.2.trans (add_le_add_right ?_ _)⟩
  linarith only [he',hI.height,mul_le_mul_of_nonneg_right hI.large hI.height.le,
    mul_le_mul_of_nonneg_right hC hI.height.le]

end Chord

end TetrominoDeposition.Cell
