/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SpatialBudget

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

lemma prefix_failure (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q s D h)
    (ha : RangeLaw P N M H (velocity P N (marks ∘ M)) a T q)
    (ht : RangeTests (velocity P N (marks ∘ M)) a b s h R f)
    (hν : |ν| ≤ 1) (j : ℕ) :
    let v := velocity P N (marks ∘ M)
    P.real {ω | ¬prefixTests (N ω) (marks (M ω)) v ν R D h (4096*A) s j f} ≤
      j*(f.card*(8*stripBudget R r q)) := by
  intro v
  let G := fun i => fun w =>
    intervalFailure N M v (gridTime s j) ν (R^8*D) w (A*h) (gridTime s i) s
  have h₁ (i : ℕ) : P.real (⋃ w ∈ f, G i w) ≤ f.card*(8*stripBudget R r q) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => interval_budget hc hf ha (ht.slopes w hw) hν _ _
  have h₂ : P.real (⋃ i ∈ Finset.range j, ⋃ w ∈ f, G i w) ≤
      j*(f.card*(8*stripBudget R r q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h₂
  intro ω hfail
  by_contra hb
  apply hfail
  intro i hi w hw Z hz u l hu hul hl
  have hn : ω ∉ G i w :=
    fun hw' => hb (mem_biUnion (Finset.mem_range.mpr hi) (mem_biUnion hw hw'))
  have hp : allDistances (N ω) (marks (M ω)) v (gridTime s j) ν (R^8*D) w (A*h)
      (gridTime s i) s := not_not.mp hn
  have he := (hp Z hz).inner u l hu hul hl
  exact he.raise (le_of_eq (by unfold spatialAllowance; ring))

end Chord

end TetrominoDeposition.Cell
