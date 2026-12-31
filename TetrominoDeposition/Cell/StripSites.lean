/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripCover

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma strip_sites (hJ : 0 ≤ J) (X : ℝ) :
    ((Finset.Icc ⌊X⌋ ⌊X+J⌋).card:ℝ) ≤ J+2 := by
  have hi := Int.floor_mono (le_add_of_nonneg_right hJ : X ≤ X+J)
  have hp : 0 ≤ ⌊X+J⌋+1-⌊X⌋ := by omega
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  push_cast
  linarith only [Int.floor_le (X+J),Int.lt_floor_add_one X]

lemma single_strip (hJ : 0 ≤ J) (hB : 0 ≤ B) (he : 0 < e) (X : ℝ)
    (hu : ∀ z, P.real (terminalHigh N M v t s w e z)*p^2 ≤ B) :
    P.real (stripHigh N M v t s w J e X)*p^2 ≤ (J+2)*B := by
  refine le_trans (weighted_cover (Finset.Icc ⌊X⌋ ⌊X+J⌋) (terminalHigh N M v t s w e)
    ?_ (fun i _ => hu i)) (mul_le_mul_of_nonneg_right (strip_sites hJ X) hB)
  rintro ω ⟨z,hz,hh⟩
  have h : z ∈ Finset.Icc ⌊X⌋ ⌊X+J⌋ :=
    Finset.mem_Icc.mpr ⟨by simpa only [Int.floor_intCast] using Int.floor_mono hz.1,
      Int.le_floor.mpr hz.2⟩
  refine mem_biUnion h ?_
  change (s:ℝ)*v w+e < lineScore (N ω) (marks (M ω)) z (spanWindow t s) .output w
  linarith only [hh,he]

lemma tail_at_site (hc : MarkedClocks α P N M)
    (t s : Time) (w e : ℝ) (z : ℤ) :
    P.real (terminalHigh N M (velocity P N (marks ∘ M)) t s w e z) ≤
      P.real {ω | e < |scoreError P N M s w z ω|} := by
  let v := velocity P N (marks ∘ M)
  have hm : MeasurableSet {x : ℝ | e < |x - (s:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun x : ℝ => |x - (s:ℝ)*v w|) by fun_prop)
  have h := congrArg ENNReal.toReal ((later_distribution hc t s z w).measure_mem_eq hm)
  refine (measureReal_mono ?_).trans_eq h
  intro ω hω
  have hh : (s:ℝ)*v w+e < lineScore (N ω) (marks (M ω)) z (spanWindow t s) .output w := hω
  change e < |laterValue (N ω) (marks (M ω)) t s z w - (s:ℝ)*v w|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  simp only [laterValue,laterScores,move_initial,scores]
  linarith only [hh]

end Chord

end TetrominoDeposition.Cell
