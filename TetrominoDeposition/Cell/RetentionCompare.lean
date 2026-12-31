/-
Le Chen. Integrate a finite stopped trial comparison over an independent field. For Chapter
13.
-/
module

public import TetrominoDeposition.Cell.TrialRefresh
public import TetrominoDeposition.Cell.StoppedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

variable {δ : unitInterval} {f g : TrialField → ℝ} {J : List Slot}

variable {Y Z C S : TrialField → ℝ}

lemma average_agrees {n : ℕ} {A B : List Trial → ℝ}
    (h : ∀ l : List Trial, l.length = n → A l = B l) (δ : unitInterval) :
    average δ n A = average δ n B :=
  le_antisymm (average_mono δ.property.1 δ.property.2 _ fun _ hl => (h _ hl).le)
    (average_mono δ.property.1 δ.property.2 _ fun _ hl => (h _ hl).ge)

lemma comparison_at (h : Represents δ J Y Z C S) (x : TrialField) :
    resample δ J Z x ≤ 4 * resample δ J Y x ∧
    resample δ J S x ≤ 16 * (δ:ℝ)^2 * resample δ J C x := by
  obtain ⟨L,F,hlen,hL⟩ := h x
  obtain ⟨hpath,hchange,_,_,hstop⟩ := stoppedTrials δ δ.property.1 δ.property.2 L
  let O := run δ false L initial
  let A := run δ true L initial
  unfold resample
  rw [←hlen]
  have hy : average δ L.length (fun l => Y (fill J x l)) =
      average δ L.length (fun l => F (O l)) :=
    average_agrees (fun l hl => (hL l hl).2.1) δ
  have hz : average δ L.length (fun l => Z (fill J x l)) =
      average δ L.length (fun l => F (A l)) :=
    average_agrees (fun l hl => (hL l hl).2.2.1) δ
  have hc : average δ L.length (fun l => C (fill J x l)) =
      average δ L.length (fun l => ((O l).eligible:ℝ)) :=
    average_agrees (fun l hl => (hL l hl).2.2.2.1) δ
  have hs : average δ L.length (fun l => S (fill J x l)) =
      average δ L.length (fun l => if 2 ≤ (A l).density then 1 else 0) :=
    average_agrees (fun l hl => (hL l hl).2.2.2.2) δ
  rw [hy,hz,hc,hs]
  refine ⟨(hchange F).trans_le ?_,hstop⟩
  rw [← average_scale]
  exact average_mono δ.property.1 δ.property.2 _ fun l hl =>
    mul_le_mul_of_nonneg_right (hpath l hl).2.1 (hL l hl).1

end TetrominoDeposition.Cell.Retention
