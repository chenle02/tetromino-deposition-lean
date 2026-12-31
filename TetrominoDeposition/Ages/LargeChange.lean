/-
Le Chen. A wide change of tilt is incompatible with a small test curvature. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AdmitMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ M u r D l J L A : ℝ}

lemma large_curvature (hv : X.SpeedInput a γ M) (hr : 0 < r) (ht : r*X.curvature u l = D)
    (hD : 0 < D) (hL : 4 ≤ L) (hA : 4*A*J < L) :
    A*(J*D) < r*X.curvature u (L*l/4) := by
  have h₀ : 0 < L := by linarith only [hL]
  have h : 4/L ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one h₀).mpr hL⟩
  have hk := curvature_scale hv h u (L*l/4)
  rw [show 4/L*(L*l/4)=l by field_simp] at hk
  have hc := mul_le_mul_of_nonneg_left hk hr.le
  rw [ht,show r*(4/L*X.curvature u (L*l/4)) =
    4*(r*X.curvature u (L*l/4))/L by ring] at hc
  linarith only [(le_div_iff₀ h₀).mp hc,mul_lt_mul_of_pos_right hA hD]

def tiltGain (X : Diagram Ω) (u r l : ℝ) (ω : Ω) :=
  X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω - 2*X.score 0 r u 0 ω

lemma gain_test (X : Diagram Ω) {H η : ℝ}
    (hg : X.law.real {ω | H/2 < X.tiltGain u r l ω} ≤ η/2)
    (hc : X.law.real {ω | H/4 ≤ |X.score 0 r u 0 ω - r*X.speed u|} ≤ η/2) :
    X.law.real {ω | H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u} ≤ η := by
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hg hc).trans_eq (by ring)))
  intro ω hω
  simp only [mem_union,mem_ofPred_eq,tiltGain] at hω ⊢
  refine or_iff_not_imp_left.mpr fun hg' => ?_
  exact le_trans (by linarith only [hω,le_of_not_gt hg'])
    (le_abs_self (X.score 0 r u 0 ω - r*X.speed u))

end Diagram

end TetrominoDeposition.Ages
