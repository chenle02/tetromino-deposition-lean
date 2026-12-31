/-
Le Chen. The probability that confinement changes the height. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksWin
public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.FixedVarianceSites
public import TetrominoDeposition.Cell.ScoreMGF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame

universe u

/-- The tail of the flat height at every earlier time, in units of B at the horizon. -/
def HeightTail (α : unitInterval) (v₀ : ℝ) (B : ℝ → ℝ) (t₀ C c : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ s : Time, s ≤ t → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      P.real {ω | z * B t < |Endgame.height (N ω) (M ω) s y 0 - (s:ℝ) * v₀|} ≤
        C * Real.exp (-(c*z))

lemma height_tail {α : unitInterval} {v B : ℝ → ℝ} (h : FixedTailBounds.{u} α v B) :
    ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧ HeightTail.{u} α (v 0) B t₀ C c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        IntervalPenalty P N M (v 0) B t₀ C c := by
  obtain ⟨-, t₀, C, c, hC, hc, h⟩ := h
  refine ⟨t₀, C, c, hC, hc, ?_, fun Ω _ P _ N M hm => (h Ω P N M hm).1⟩
  intro Ω _ P _ N M hm t ht s hs y z hz
  refine le_trans ?_ ((h Ω P N M hm).2.1 t ht s hs y z hz)
  rw [flatRisk]
  exact le_add_of_nonneg_right measureReal_nonneg

/-- The exceptional probability of a winner that leaves the interval of radius r. -/
lemma exit_risk {α : unitInterval} {v₀ t₀ C c : ℝ} {B : ℝ → ℝ} (hC : 0 < C)
    (hT : HeightTail.{u} α v₀ B t₀ C c) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α P N M)
    (hI : IntervalPenalty P N M v₀ B t₀ C c) {S r : ℕ} (hS : t₀ ≤ S)
    (y : ℤ) {K : ℝ} (hK : 1 ≤ K)
    (hr : 3 * (K * B S) + |v₀| < ((r:ℝ) + 1) / (2 * B S)) :
    P.real {ω | Endgame.height (N ω) (M ω) (S:Time) y 0 ≠
        limited .path y r (N ω) (M ω) (S:Time) 0} ≤
      (2 * S + 4) * (C * Real.exp (-(c*K))) := by
  have hS' : t₀ ≤ (((S:ℕ):Time):ℝ) := by simpa using hS
  have eS : (((S:ℕ):Time):ℝ) = S := by simp
  set A := fun (s : Time) (z : ℤ) =>
    {ω | K * B S < |Endgame.height (N ω) (M ω) s z 0 - (s:ℝ) * v₀|} with hA
  have memA : ∀ s z ω, ω ∉ A s z →
      |Endgame.height (N ω) (M ω) s z 0 - (s:ℝ) * v₀| ≤ K * B S := fun s z ω h => by
    by_contra! hlt
    exact h hlt
  set I := intervalEvent N M v₀ B (S:Time) y K with hIdef
  set F := (⋃ j ∈ Finset.range (S+1), (A ((j:ℕ):Time) (y+(r+1)) ∪ A ((j:ℕ):Time) (y-(r+1)))) ∪
    (A (S:Time) y ∪ I) with hF
  have pA : ∀ s : Time, s ≤ (S:Time) → ∀ z, P.real (A s z) ≤ C * Real.exp (-(c*K)) :=
    fun s hs z => by
      have := hT Ω P N M hm (S:Time) hS' s hs z K hK
      rwa [eS] at this
  have pI : P.real I ≤ C * Real.exp (-(c*K)) := hI (S:Time) hS' y K hK
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | Endgame.height (N ω) (M ω) (S:Time) y 0 ≠
      limited .path y r (N ω) (M ω) (S:Time) 0} → ω ∈ F := by
    filter_upwards [search_event hm.1] with ω hω hne
    by_contra hnF
    simp only [hF, mem_union, mem_iUnion, not_or, not_exists] at hnF
    obtain ⟨h1, h2, h3⟩ := hnF
    refine hne (confined_wins (v := v₀) (β := B S) (K := K) hω.1 ?_ ?_ ?_ hr)
    · intro j hj z hz
      have h4 := h1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have h5 : ω ∉ A ((j:ℕ):Time) z := by
        rcases (abs_eq (by positivity : (0:ℤ) ≤ (r:ℤ)+1)).mp hz with h | h
        · rw [show z = y + (r+1) by omega]; exact h4.1
        · rw [show z = y - (r+1) by omega]; exact h4.2
      have h6 := (le_abs_self _).trans (memA _ _ _ h5)
      simp only [NNReal.coe_natCast] at h6
      linarith
    · intro u hu x q hq
      by_contra! hlt
      refine h3 ⟨u, hu, x, y, q, ?_, hq, ?_⟩
      · simp only [sub_self, abs_zero]; positivity
      · rw [eS]; exact hlt
    · have h6 := (abs_le.mp (memA _ _ _ h2)).1
      rw [eS] at h6
      linarith
  have p0 : 0 ≤ C * Real.exp (-(c*K)) := by positivity
  calc _ ≤ P.real F := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (∑ _j ∈ Finset.range (S+1), 2 * (C * Real.exp (-(c*K)))) +
        2 * (C * Real.exp (-(c*K))) := by
      refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
      · refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' : ((j:ℕ):Time) ≤ (S:Time) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine (measureReal_union_le _ _).trans ?_
        linarith [pA _ hj' (y+(r+1)), pA _ hj' (y-(r+1))]
      · refine (measureReal_union_le _ _).trans ?_
        linarith [pA (S:Time) le_rfl y]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end TetrominoDeposition.Cell.SquareBlocksProof
