/-
Le Chen. A simultaneous comparison of starts for two terminal shifts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WinnerTail
public import TetrominoDeposition.Ages.SlabScore
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ t m w a : ℝ} {j z p q : ℤ}

/-- Only displacement bounds are used, so the comparison holds for
any three maximizing starts within these windows. -/
lemma winner_gap (hm : 1 ≤ m) (hw : 1 ≤ w) (hj : j = ⌈(4*m+2)*w⌉)
    (hz : |(z:ℝ)-a| ≤ m*w) (hp : |(p:ℝ)-j-a| ≤ m*w)
    (hq : |(q:ℝ)-(-j:ℤ)-a| ≤ m*w) :
    (p:ℝ)-z ∈ Icc w ((6*m+3)*w) ∧ (z:ℝ)-q ∈ Icc w ((6*m+3)*w) := by
  have hlo : (4*m+2)*w ≤ (j:ℝ) := by rw [hj]; exact Int.le_ceil _
  have hhi : (j:ℝ) < (4*m+2)*w + 1 := by rw [hj]; exact Int.ceil_lt_add_one _
  have hm' := mul_le_mul_of_nonneg_right hm (zero_le_one.trans hw)
  rw [Int.cast_neg] at hq
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  constructor <;> constructor <;>
    linarith only [hlo,hhi,hw,hm',hz₁,hz₂,hp₁,hp₂,hq₁,hq₂]

/-- The three winners exist together and are ordered with a quantitative
gap, except on a single event bounded by the sum of the three tails. -/
lemma winner_gap_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.Tails c C u r l D ξ) (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D)
    (ht' : 1 ≤ t) (hw : 1 ≤ D/l) (hj : j = ⌈(4*(4*t)+2)*(D/l)⌉) :
    X.law.real {ω | ¬ ∃ z p q : ℤ,
      X.HasScore 0 r u z 0 ω (X.score 0 r u 0 ω) ∧
      X.HasScore 0 r u p j ω (X.score 0 r u j ω) ∧
      X.HasScore 0 r u q (-j) ω (X.score 0 r u (-j) ω) ∧
      (p:ℝ)-z ∈ Icc (D/l) ((6*(4*t)+3)*(D/l)) ∧
      (z:ℝ)-q ∈ Icc (D/l) ((6*(4*t)+3)*(D/l))} ≤ 6*C*Real.exp (-c*t) := by
  let E (y : ℤ) := {ω | ∃ x : ℤ, X.HasScore 0 r u x y ω (X.score 0 r u y ω) ∧
    (4*t)*(D/l) < |(x:ℝ)-y-ξ*r|}
  have he (y : ℤ) : X.law.real (E y) ≤ 2*C*Real.exp (-c*t) :=
    winner_tail h ht hl hr hD ht' y
  have hu : X.law.real (E 0 ∪ E j ∪ E (-j)) ≤ 6*C*Real.exp (-c*t) :=
    (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (he 0) (he j))) (he (-j))).trans_eq (by ring))
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hn
  by_contra bad
  obtain ⟨z,hz⟩ := score_winner hω.1 hω.2 0 r u 0
  obtain ⟨p,hp⟩ := score_winner hω.1 hω.2 0 r u j
  obtain ⟨q,hq⟩ := score_winner hω.1 hω.2 0 r u (-j)
  have hz' : |(z:ℝ)-(0:ℤ)-ξ*r| ≤ (4*t)*(D/l) :=
    le_of_not_gt fun ht => bad (Or.inl (Or.inl ⟨z,hz,ht⟩))
  rw [Int.cast_zero,sub_zero] at hz'
  refine hn ⟨z,p,q,hz,hp,hq,winner_gap (by linarith only [ht'] : 1 ≤ 4*t) hw hj hz' ?_ ?_⟩
  · exact le_of_not_gt fun ht => bad (Or.inl (Or.inr ⟨p,hp,ht⟩))
  · exact le_of_not_gt fun ht => bad (Or.inr ⟨q,hq,ht⟩)

end TetrominoDeposition.Ages.Diagram
