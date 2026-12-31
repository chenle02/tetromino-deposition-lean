/-
Le Chen. The fitted slope stays away from zero with positive probability. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapNonzeroCost
public import TetrominoDeposition.Ages.GapUniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma nonzero (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (ν.prod X.law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ)
    (hf : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n}) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, 2*β ≤ ν.real {P | β < |Y.S n P|} := by
  have hν := G.limit.1
  obtain ⟨d,hd,hflat⟩ := hf
  have hη : 0 < d/6 := by positivity
  obtain ⟨A,hA,ht⟩ := Y.winner_tight G hη
  have ha := zero_lt_one.trans_le hA
  let β := min (1/8) (min ((1/32)/A) (d/12))
  have hb : 0 < β := by unfold β; positivity
  have hb₁ : β ≤ 1/8 := min_le_left _ _
  have hb₂ : β*A ≤ 1/32 := (le_div_iff₀ ha).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : β ≤ d/12 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,hb,?_⟩
  filter_upwards [hflat,ht,Y.uniform_upper G hA (show (0:ℝ) < 1/32 by norm_num) hη,
    hl (1/16) (by norm_num) _ hη] with n hf' ht' hu hl'
  have hs : ν.real {P | 1/8 < |Y.S n P|} ≤ ν.real {P | β < |Y.S n P|} :=
    measureReal_mono fun _ h => hb₁.trans_lt h
  have he := hf'.trans ((Y.low_flat_cost G n hb hb₂).trans
    (add_le_add ht' (add_le_add hl' (add_le_add hu le_rfl))))
  linarith only [hb₃,he,hs]

end GapRow

end TetrominoDeposition.Ages.Diagram
