/-
Le Chen. A change of the restricted height is an exit or a low confined return. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Restriction.Paths
public import TetrominoDeposition.Ring.ConditionalExit.Target
public import TetrominoDeposition.Ring.ConditionalReturn.WordLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.Restriction

open Graphical Lift Confined Returns

variable {L : ℕ} [NeZero L]

lemma start_mem (x : ℤ) {W : ℝ} (hW : 0 ≤ W) : x ∈ exitStarts (x:ℝ) W := by
  simp only [exitStarts, Finset.mem_toList, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor <;> linarith

/-- Pathwise split. With W = b² and j ≥ 1: the restricted height is at most the
height; the difference is at most |H − ℓ| + (ℓ − Q)₊; and a change is either an
exit of distance j·W with reward above ℓ − g, or a confined return at least g
below ℓ. -/
lemma change_split {w : List (Letter L)} (hw : Fits w) (x : ℤ) {j : ℕ} (hj : 1 ≤ j) (b ℓ g : ℝ) :
    let H := run w 0 (x : ZMod L)
    let Hj := height w x (b^2) j
    let Q := ((sSup (confinedWeights w x (b^2/16)) : ℤ) : ℝ)
    Hj ≤ H ∧ H - Hj ≤ |H - ℓ| + max (ℓ - Q) 0 ∧
      (Hj < H → wins (some (exitStarts (x:ℝ) (b^2), (x:ℝ), j*b^2)) 0 0 (ℓ - g) w ∨
        g ≤ max (ℓ - Q) 0) := by
  intro H Hj Q
  have hb : (0:ℝ) ≤ b^2 := sq_nonneg b
  have hr : (0:ℝ) ≤ j*b^2 := by positivity
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hrr : b^2/16 ≤ j*b^2 := by nlinarith
  have hQ : Q ≤ ((sSup (weights w x (j*b^2)) : ℤ) : ℝ) :=
    Int.cast_le.mpr (confined_le_weights w x (by positivity) hrr)
  have hQH : Q ≤ Hj := by
    simp only [Hj, height]
    split_ifs
    · exact hQ.trans (weights_le_run hw x hr)
    · exact hQ
  have hle : Hj ≤ H := by
    simp only [Hj, height]
    split_ifs
    · exact le_rfl
    · exact weights_le_run hw x hr
  refine ⟨hle,?_,fun hlt => ?_⟩
  · have h1 : H - ℓ ≤ |H - ℓ| := le_abs_self _
    have h2 : ℓ - Q ≤ max (ℓ - Q) 0 := le_max_left _ _
    linarith
  · by_cases hlow : H ≤ ℓ - g
    · right
      have : g ≤ ℓ - Q := by linarith
      exact this.trans (le_max_left _ _)
    · left
      push Not at hlow
      have hfull : ¬ (L:ℝ)/4 ≤ j * b^2 := by
        intro h
        simp only [Hj, height, h, ↓reduceIte] at hlt
        exact lt_irrefl _ hlt
      have hHj : Hj = ((sSup (weights w x (j*b^2)) : ℤ) : ℝ) := by
        simp only [Hj, height, hfull, ↓reduceIte]
      rw [hHj] at hlt
      obtain ⟨p,hp,⟨z,hz,hfar⟩,hq⟩ := gain_leaves hw x hr (ℓ - g) hlt hlow
      refine ⟨x,p,hp,⟨start_mem x hb,z,hz,hfar.le⟩,?_⟩
      simpa using hq

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The exit on the window (t,u] has the probability of the exit on (0,u−t]. -/
lemma exit_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N M)
    {t u : Time} (htu : t ≤ u) (test : Visit) (h : ℝ) :
    P.real {ω | wins (some test) 0 0 h ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t))} =
      P.real {ω | onRing L (u - t) test h (N ω) (M ω)} := by
  let E := {W : List (Letter L) | wins (some test) 0 0 h W}
  have he := (word_law L hm htu).measure_mem_eq (to_countable E).measurableSet
  exact congrArg ENNReal.toReal he

end TetrominoDeposition.Ring.Restriction
