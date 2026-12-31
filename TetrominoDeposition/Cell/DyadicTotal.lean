/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.DyadicFailure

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

/-- Charge a level by the square of the duration ratio. The two
children together use at most half their parent's total budget. -/
lemma dyadic_total (hc : MarkedClocks α P N M) (hν : |ν| ≤ 1) (hJ : 2 ≤ J)
    (hL : 0 < L) (he : 0 < e) (d : Time)
    (hp : ∀ s : Time, 1 ≤ (s:ℝ) → (s:ℝ) ≤ L →
      v w ≤ pieceTolerance L e s ∧ ∀ t : Time,
        P.real (spatialFailure N M v d ν J w (pieceTolerance L e s) t s) ≤ Y*((s:ℝ)/L)^2)
    (s : Time) (hs : 1 ≤ (s:ℝ)) (hl : (s:ℝ) ≤ L) (t : Time) :
    P.real (intervalFailure N M v d ν J w (pieceTolerance L e s) t s) ≤ 2*Y*((s:ℝ)/L)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (s:ℝ)
  induction k generalizing s t with
  | zero => simp only [Nat.cast_zero] at hk; linarith
  | succ k ih =>
    obtain ⟨hv,hp'⟩ := hp s hs hl
    have hs' := zero_lt_one.trans_le hs
    by_cases h : (s:ℝ) ≤ 2
    · refine (leaf_failure hc hν hJ h hv (tolerance_pos he hs' hL).le d t).trans ?_
      linarith only [hp' t,measureReal_nonneg
        (μ:=P) (s:=spatialFailure N M v d ν J w (pieceTolerance L e s) t s)]
    have hm : ((s/2:Time):ℝ) = (s:ℝ)/2 := by simp
    push_cast at hk
    have h₁ : 1 ≤ ((s/2:Time):ℝ) := by linarith
    have h₂ : ((s/2:Time):ℝ) ≤ L := by linarith
    have h₃ : ((s/2:Time):ℝ) < k := by linarith
    refine (split_failure hc (by linarith : 0 < J) hL hs' he v ν w d t).trans ?_
    refine (add_le_add (hp' t)
      (add_le_add (ih _ h₁ h₂ t h₃) (ih _ h₁ h₂ (t+s/2) h₃))).trans ?_
    rw [hm]
    exact le_of_eq (by ring)

end Chord

end TetrominoDeposition.Cell
