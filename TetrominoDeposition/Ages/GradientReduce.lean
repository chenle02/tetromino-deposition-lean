/-
Le Chen. Dividing the averaged comparison by the chosen number of sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GradientAverage
public import TetrominoDeposition.Ages.FineScoreChain
public import TetrominoDeposition.Ages.SmallGradient
import Mathlib.Tactic.FieldSimp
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

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

lemma gradient_reduce {t A : ℝ} (h : LineInput.{v}) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hg : X.GradientInput a M) (hu : |u| ≤ a)
    (hT : 1 ≤ T) (ht : T ≤ t) (hcap : 0 < cap) (hk : 0 < k)
    (hN : k/8*X.width u θ cap T ≤ (N:ℝ)) (hm : X.Multiplier L u θ cap T)
    (hd : ∀ z : ℝ, 0 ≤ z →
      (N:ℝ)*X.ageDistance u (T+z) T ≤ 2*(X.mean (T+z) u-X.mean z u-X.mean T u)
        + A*X.envelope u θ T) :
    X.ageDistance u t T ≤ (4*L+2*A)/(k/8)*X.slope u θ cap T := by
  obtain ⟨n,hn,_,hb,_⟩ := hm
  have had : X.Admissible u θ cap T (2^n) := hn.1
  have hf := (fine_score_deficit hs hu (right_mem_Icc.mpr hT) had).trans hb.2
  have ht' := zero_lt_one.trans_le hT
  have he := envelope_pos (θ := θ) hs hu hT
  have hh : 0 < X.slope u θ cap T := cutoff_pos hv hcap ht' he u
  have hw : 0 < X.width u θ cap T := div_pos he hh
  have hd' : 0 ≤ X.ageDistance u t T := integral_nonneg fun _ => abs_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < k/8*X.width u θ cap T by positivity)
  refine (mul_le_mul_of_nonneg_right hN hd').trans
    ((gradient_average h hs hg hu ht' (Nat.cast_nonneg _) hd t ht).trans ?_)
  calc
    _ ≤ (4*L+2*A)*X.envelope u θ T := by linarith only [hf]
    _ = _ := by
      unfold width
      field_simp

end Diagram

end TetrominoDeposition.Ages
