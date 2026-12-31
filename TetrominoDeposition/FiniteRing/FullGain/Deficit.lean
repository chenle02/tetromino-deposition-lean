/-
Le Chen. L:full-gain. The deficit at column zero is the piece height times the terminal run of
misses. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Fresh
public import TetrominoDeposition.FiniteRing.FullGain.Rectangle

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Stream L} {p : Shape}

def deficit (p : Shape) (n : ℕ) (f : Surface L) : ℝ :=
  n * (pieceHeight (p,false) : ℝ) - f 0

lemma step (hL : 3 ≤ L) (hp : ExceptionalShape L p)
    (hw : Landing.width (p,false) < L) {z : Stream L} (hz : ∀ n, (z n).2.1 = p)
    (n : ℕ) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    φ (deficit p (n+1) (height z (n+1))) =
      {a : Letter L | ¬ Hit a}.indicator (fun _ => (1:ℝ)) (z n) *
        φ (deficit p n (height z n) + pieceHeight (p,false)) := by
  have e : height z (n+1) = launch (height z n) (z n) := by
    rw [height, List.range_succ, List.map_append, List.map_singleton, run_snoc]
    rfl
  rw [e]
  by_cases ht : Hit (z n)
  · rw [indicator_of_notMem (show z n ∉ {a : Letter L | ¬ Hit a} from not_not.mpr ht), zero_mul]
    obtain ⟨j,hj,hx⟩ := ht
    have he := flat_on hp (hz n) hw (timeline hL hp hw hz n) j hj
    rw [hx] at he
    rw [deficit, he, Nat.cast_succ, add_mul, one_mul, sub_self, hφ]
  · rw [indicator_of_mem (show z n ∈ {a : Letter L | ¬ Hit a} from ht), one_mul]
    have ho : ∀ j ∈ footprint (z n).2, (z n).1 + j ≠ 0 := fun j hj he => ht ⟨j,hj,he⟩
    unfold deficit
    rw [off_foot _ _ _ ho, Nat.cast_succ]
    congr 1
    ring

lemma update (ha : Admissible L μ) (hp : ExceptionalShape L p) (hs : OnlyShape μ p)
    (hz : IID P (letterLaw L μ) Z) (n : ℕ) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    (∫ ω, φ (deficit p (n+1) (height (Z ω) (n+1))) ∂P) =
    (1 - (Landing.width (p,false) : ℝ) / L) *
      ∫ ω, φ (deficit p n (height (Z ω) n) + pieceHeight (p,false)) ∂P := by
  refine (integral_congr_ae ?_).trans (fresh ha hs hz n
    (fun f => φ (deficit p n f + pieceHeight (p,false))))
  filter_upwards [shapes hs hz] with ω hω using step ha.1 hp (fit ha hs) hω n φ hφ

end TetrominoDeposition.FiniteRing.Gain
