/-
Le Chen. Transfer the expected excess of a box across a final interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TransferTail
public import TetrominoDeposition.Ages.TransferLayers
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u p τ B w : ℝ}

/-- The full mean estimate. Neither p nor p+τ is restricted to the horizon. -/
lemma transfer_mean (h : LineInput.{v}) (hk : X.KernelInput) (hb : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hp : 0 ≤ p) (ht : 0 ≤ τ) {i : ℤ}
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    (F : Finset ℤ) (hn : F.Nonempty) (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) :
    let Y := fun ω => max (F.sup' hn (fun x => X.score 0 p u x ω) +
      τ*X.speed u - X.mean (p+τ) u - B) 0
    Integrable Y X.law ∧ (∫ ω, Y ω ∂X.law) ≤ 4*X.fluct (p+τ) u / 3 := by
  intro Y
  obtain ⟨y,hy⟩ := transfer_endpoint h hk hp ht hs F hF
  obtain ⟨hi,he⟩ := transfer_fluct h hb hu (add_nonneg hp ht) y
  have hj := transfer_sup_integrable (X.score_integrable h 0 p u) F hn
  have hY : Integrable Y X.law :=
    (((hj.add (integrable_const _)).sub (integrable_const _)).sub
      (integrable_const _)).sup (integrable_const _)
  have htail (z : ℝ) (hz : 0 < z) :
      X.law.real {ω | z < Y ω} * (3/4) ≤
        X.law.real {ω | z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u|} := by
    have hset : {ω | z < Y ω} =
        {ω | ∃ x ∈ F, z < X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B} := by
      ext ω
      simp only [Y, mem_ofPred_eq, lt_max_iff, not_lt_of_ge hz.le, or_false,
        lt_sub_iff_add_lt, ← sub_lt_iff_lt_add, Finset.lt_sup'_iff]
    rw [hset]
    exact hy z
  have hm := transfer_layers hY (Eventually.of_forall fun _ => le_max_right _ _)
    hi (Eventually.of_forall fun _ => abs_nonneg _) htail
  exact ⟨hY, by linarith only [hm,he]⟩

end TetrominoDeposition.Ages.Diagram
