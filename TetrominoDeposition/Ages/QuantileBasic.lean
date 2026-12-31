/-
Le Chen. Thresholds for the score and its translation by the central speed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Upper score quantile with the strict exceedance convention at atoms. -/
def topQuant (p w δ : ℝ) : ℝ :=
  sInf {x : ℝ | X.law.real {ω | x < X.score 0 p w 0 ω} ≤ δ}

/-- Every slope w is centred with the same speed at u. -/
def centreQuant (u p w δ : ℝ) : ℝ := X.topQuant p w δ - p * X.speed u

variable {a p w δ r : ℝ}

lemma topQuant_isLeast (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) :
    IsLeast {x : ℝ | X.law.real {ω | x < X.score 0 p w 0 ω} ≤ δ} (X.topQuant p w δ) := by
  obtain ⟨_, h⟩ := hq w hw δ hδ p hp
  exact (h p ⟨hp, le_rfl⟩).1

lemma topQuant_upper (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) :
    X.law.real {ω | X.topQuant p w δ < X.score 0 p w 0 ω} ≤ δ :=
  (X.topQuant_isLeast hq hw hδ hp).1

lemma topQuant_strict (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) {s : ℝ} (hs : s < X.topQuant p w δ) :
    δ < X.law.real {ω | s < X.score 0 p w 0 ω} :=
  lt_of_not_ge fun h => hs.not_ge ((X.topQuant_isLeast hq hw hδ hp).2 h)

lemma centreQuant_isLeast (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) (u : ℝ) :
    IsLeast {x : ℝ | X.law.real {ω | x < X.score 0 p w 0 ω - p * X.speed u} ≤ δ}
      (X.centreQuant u p w δ) := by
  have h := X.topQuant_isLeast hq hw hδ hp
  have e (s : ℝ) : {ω | s < X.score 0 p w 0 ω - p * X.speed u} =
      {ω | s + p * X.speed u < X.score 0 p w 0 ω} := by
    ext ω
    exact lt_sub_iff_add_lt
  constructor
  · rw [mem_ofPred_eq, e, centreQuant, sub_add_cancel]
    exact h.1
  · intro s hs
    rw [mem_ofPred_eq, e] at hs
    exact sub_le_iff_le_add.mpr (h.2 hs)

lemma centreQuant_upper (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) (u : ℝ) :
    X.law.real {ω | X.centreQuant u p w δ < X.score 0 p w 0 ω - p * X.speed u} ≤ δ :=
  (X.centreQuant_isLeast hq hw hδ hp u).1

lemma centreQuant_strict (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hp : 0 ≤ p) {u s : ℝ} (hs : s < X.centreQuant u p w δ) :
    δ < X.law.real {ω | s < X.score 0 p w 0 ω - p * X.speed u} :=
  lt_of_not_ge fun h => hs.not_ge ((X.centreQuant_isLeast hq hw hδ hp u).2 h)

lemma centreQuant_bounded (hq : X.Quantiles a) (hw : |w| ≤ a+1) (hδ : δ ∈ Ioo 0 1)
    (hr : 0 ≤ r) (u : ℝ) :
    ∃ M : ℝ, ∀ p ∈ Icc 0 r, |X.centreQuant u p w δ| ≤ M := by
  obtain ⟨M, hM⟩ := hq w hw δ hδ r hr
  refine ⟨M + r * |X.speed u|, fun p hp => ?_⟩
  have hm : |X.topQuant p w δ| ≤ M := (hM p hp).2
  have ht : |p * X.speed u| ≤ r * |X.speed u| := by
    rw [abs_mul, abs_of_nonneg hp.1]
    exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)
  unfold centreQuant
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp ht]

end TetrominoDeposition.Ages.Diagram
