/-
Le Chen. Joining two lower quantiles to bound the loss at the upper level. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TypicalScores
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
  {a u p w δ r H : ℝ}

lemma typical_level (hδ : 0 < δ) (hd : 9*δ < 1) :
    1-4*δ ∈ Ioo (0:ℝ) 1 ∧ δ ≤ (1-4*δ)^2 := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  linarith only [hd, sq_nonneg δ]

/-- The typical interval must meet the event below the lower quantile,
since the exceptional probabilities sum to strictly less than one. -/
lemma typical_top_lower (hq : X.Quantiles a) (hw : |w| ≤ a+1)
    (hp : 0 ≤ p) (hδ : 0 < δ) (hd : 9*δ < 1)
    (ht : X.law.real {ω | 5 * (H/δ) <
      |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|} ≤ 3*δ) :
    X.topQuant p w δ - 5 * (H/δ) ≤ X.topQuant p w (1-4*δ) := by
  let A := {ω | 5 * (H/δ) <
    |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|}
  let B := {ω | X.topQuant p w (1-4*δ) < X.score 0 p w 0 ω}
  have hb := X.topQuant_upper hq hw (typical_level hδ hd).1 hp
  have hprob : X.law.real (A ∪ B) ≤ 3*δ + (1-4*δ) :=
    (measureReal_union_le _ _).trans (add_le_add ht hb)
  by_contra! h
  have hfull : A ∪ B = univ := by
    refine eq_univ_of_forall fun ω => ?_
    by_contra he
    simp only [A, B, centreQuant, mem_union, mem_ofPred_eq, not_or, not_lt] at he
    linarith only [he.2, (abs_le.mp he.1).1, h]
  rw [hfull, probReal_univ] at hprob
  linarith only [hprob, hδ]

/-- A join at tail level 1−4δ gives a quantile at level (1−4δ)²,
which is at most the desired quantile at tail level δ. -/
lemma typical_join (hq : X.Quantiles a) (hw : |w| ≤ a+1)
    (hδ : δ ∈ Ioo 0 1) (hd : 9*δ < 1)
    (ht : ∀ p ∈ Icc 0 r, X.law.real {ω | 5 * (H/δ) <
      |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|} ≤ 3*δ)
    (hj : ∀ w : ℝ, |w| ≤ a+1 → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q ≤ r →
      X.centreQuant u p w (1-4*δ) + X.centreQuant u q w (1-4*δ) ≤
        X.centreQuant u (p+q) w ((1-4*δ)^2))
    (p q : ℝ) (hp : 0 ≤ p) (hq' : 0 ≤ q) (hpq : p+q ≤ r) :
    X.centreQuant u p w δ + X.centreQuant u q w δ - 10 * (H/δ) ≤
      X.centreQuant u (p+q) w δ := by
  have hx := X.typical_top_lower hq hw hp hδ.1 hd (ht p ⟨hp, by linarith⟩)
  have hy := X.typical_top_lower hq hw hq' hδ.1 hd (ht q ⟨hq', by linarith⟩)
  obtain ⟨hlevel, hle⟩ := typical_level hδ.1 hd
  have hn := add_nonneg hp hq'
  have he : X.centreQuant u (p+q) w ((1-4*δ)^2) ≤ X.centreQuant u (p+q) w δ :=
    (X.centreQuant_isLeast hq hw (quantile_square hlevel) hn u).2
      ((X.centreQuant_upper hq hw hδ hn u).trans hle)
  have h := (hj w hw p q hp hq' hpq).trans he
  unfold centreQuant at h ⊢
  linarith only [h, hx, hy]

end TetrominoDeposition.Ages.Diagram
