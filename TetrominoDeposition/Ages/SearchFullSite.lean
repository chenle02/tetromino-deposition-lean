/-
Le Chen. A full piece controlled by the flat search at each terminal site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.JoinLaw
public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u r w t l : ℝ}

/-- A tilted winner has a large flat reward or starts far from the terminal. -/
lemma search_score (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hr : 0 ≤ r) (hw : |w| ≤ 1) (ht : C*(1+r) ≤ t) (s : ℝ) (y : ℤ) :
    X.law.real {ω | 2*t < X.score s r w y ω} ≤ C*Real.exp (-c*t) := by
  refine le_trans (congrArg ENNReal.toReal (X.score_exceed_eq h s r w y (2*t))).le ?_
  refine le_trans ?_ (hs.2 r hr t ht)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hn hω
  obtain ⟨x,hx⟩ := score_winner hn.1 hn.2 0 r w 0
  have hq := hx.tilt 0
  rw [zero_sub,Int.cast_zero,sub_zero,neg_mul,← sub_eq_add_neg] at hq
  refine ⟨x,_,hq,?_⟩
  by_contra he
  simp only [not_or,not_lt] at he
  have hxt : |w*(x:ℝ)| ≤ t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans he.1
  change 2*t < X.score 0 r w 0 ω at hω
  linarith only [hω,(abs_le.mp he.2).2,(abs_le.mp hxt).2]

lemma search_site (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hr : 0 ≤ r) (hu : |u| ≤ 1/4) (hl : 0 < l) (hl' : l ≤ 1) (ht : C*(1+r) ≤ t)
    (s : ℝ) (y : ℤ) :
    X.law.real {ω | ∃ x q, X.HasScore s r u x y ω q ∧ 2*t < q + l/2*|(x:ℝ)-y|} ≤
      2*(C*Real.exp (-c*t)) := by
  have hp : |u+l/2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hl,hl']
  have hm : |u-l/2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hl,hl']
  rw [two_mul (C*_)]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add
    (search_score h hk hs hr hp ht s y) (search_score h hk hs hr hm ht s y)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hn
  rintro ⟨x,q,hq,hz⟩
  have he := hq.penalty hn.1 hn.2 (l/2) 0 0
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at he
  exact lt_max_iff.mp (hz.trans_le he)

lemma search_box (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hr : 0 ≤ r) (hu : |u| ≤ 1/4) (hl : 0 < l) (hl' : l ≤ 1) (ht : C*(1+r) ≤ t)
    (s : ℝ) (F : Finset ℤ) :
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore s r u x y ω q ∧ 2*t < q + l/2*|(x:ℝ)-y|} ≤
      F.card*(2*(C*Real.exp (-c*t))) := by
  let E (y : ℤ) := {ω | ∃ x q, X.HasScore s r u x y ω q ∧ 2*t < q + l/2*|(x:ℝ)-y|}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le F E).trans ?_)
  · rintro ω ⟨y,hy,hω⟩
    exact mem_iUnion₂.mpr ⟨y,hy,hω⟩
  · refine (Finset.sum_le_sum fun y _ => search_site h hk hs hr hu hl hl' ht s y).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]

end TetrominoDeposition.Ages.Diagram
