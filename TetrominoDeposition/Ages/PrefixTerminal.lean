/-
Le Chen. Converting the final excess to a tail at the original scale. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixExtension
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

lemma prefix_terminal {Q : ℝ} (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (ha : 0 < a) (hh : X.Horizons a (1/8) cap k K)
    (hf : X.FlatRatios cap ζ R b L) (hz : 0 < ζ) (hK : 0 < K) (hL : 0 < L)
    (ht : 1 ≤ t) (htT : t ≤ T) (hT : T ≤ J*t)
    (hq : Q ≤ U*X.envelope 0 (1/8) t) (hU : 0 ≤ U)
    (hA : U+K*(L*J) ≤ A) (hZ : 1 ≤ z) (y : ℤ) :
    X.law.real {ω | A*z*X.envelope 0 (1/8) t-Q < X.score 0 T 0 y ω-T*X.speed 0}
      ≤ 2*K*Real.exp (-k*z) := by
  have hu : |(0:ℝ)| ≤ a := by simpa using ha.le
  have ht' := zero_lt_one.trans_le ht
  have hB := envelope_pos (θ := 1/8) hs hu ht
  obtain ⟨l,D,hl,hD,_,_,hd,_,htail,_⟩ := flat_terminal hs ha hh (ht.trans htT)
  have hb := flat_ratio_upper hf hz hL hB ht htT
  have hd' : D ≤ K*(L*J)*X.envelope 0 (1/8) t := by
    rw [mul_assoc K]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ ht').mpr hT) hL.le) hB.le)) hK.le)
  have he : z*D ≤ A*z*X.envelope 0 (1/8) t-Q := by
    have hz' := zero_lt_one.trans_le hZ
    linarith only [hq,mul_le_mul_of_nonneg_left hd' hz'.le,
      mul_le_mul_of_nonneg_right hA (mul_pos hz' hB).le,
      mul_le_mul_of_nonneg_right hZ (mul_nonneg hU hB.le)]
  have hm : MeasurableSet {x : ℝ | z*D < |x-T*X.speed 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hlaw : X.law.real {ω | z*D < |X.score 0 T 0 y ω-T*X.speed 0|} =
      X.law.real {ω | z*D < |X.score 0 T 0 0 ω-T*X.speed 0|} :=
    congrArg ENNReal.toReal ((X.score_law h 0 T 0 y).measure_mem_eq hm)
  refine le_trans ?_ (hlaw.trans_le (through_tail h hk htail
    (right_mem_Icc.mpr (ht'.le.trans htT)) hl hD z hZ))
  exact measureReal_mono fun _ h' => (he.trans_lt h').trans_le (le_abs_self _)

end Diagram

end TetrominoDeposition.Ages
