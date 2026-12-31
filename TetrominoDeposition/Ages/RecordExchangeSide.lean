/-
Le Chen. Keeping a separated near-maximizer on either side of a central winner. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.RecordExchangeScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u w r l L R C D : ℝ} {y Z j : ℤ}

/-- The signed distance f is measured from Z in the direction of the change
of slope. Use the tilted winner through equality, and exchange beyond it. -/
lemma exchange_candidate (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hL : 1 ≤ L) (hD : 0 < D) (hR : 1 ≤ R) (hC : L*R ≤ C)
    (f : ℤ → ℝ) (hf : ∀ i : ℤ, (w-u)*((i : ℝ)-Z) = L*l*f i)
    (hc : ∀ i, f j < f i → (0 < y ∧ j ≤ i) ∨ (y < 0 ∧ i ≤ j))
    (hj : X.HasScore 0 r u j y ω (X.score 0 r u y ω))
    (hs : f j ∈ Icc (D/l) (R*(D/l)))
    (hg : D/4 < X.score 0 r w 0 ω - X.score 0 r u 0 ω - (w-u)*Z)
    (hb : X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
      (X.score 0 r w 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ∃ i : ℤ, 1/(4*L)*(D/l) ≤ f i ∧ f i ≤ C*(D/l) ∧
      ∃ q, X.HasScore 0 r u i 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h₄ : 0 < 4*L := by linarith only [hL]
  have ht := mul_pos hL' hl
  have hw := div_pos hD hl
  have hRC : R ≤ C := (le_mul_of_one_le_left (zero_le_one.trans hR) hL).trans hC
  have hu := hs.2.trans (mul_le_mul_of_nonneg_right hRC hw.le)
  obtain ⟨i,hi⟩ := score_winner hn hd 0 r w 0
  rcases le_or_gt (f i) (f j) with hij|hji
  · have hi' := hi.tilt u
    simp only [Int.cast_zero,sub_zero] at hi'
    refine ⟨i,?_,hij.trans hu,_,hi',?_⟩
    · apply le_of_mul_le_mul_left _ ht
      rw [show L*l*(1/(4*L)*(D/l)) = (4*L*(1/(4*L))) * (l*(D/l))/4 by ring,
        mul_div_cancel₀ _ h₄.ne',mul_div_cancel₀ _ hl.ne',one_mul,← hf]
      linarith only [hi'.le_score hn hd,hg]
    · have hcost : L*l*f i ≤ C*D := by
        refine (mul_le_mul_of_nonneg_left (hij.trans hs.2) ht.le).trans ?_
        rw [show L*l*(R*(D/l)) = L*R*(l*(D/l)) by ring,mul_div_cancel₀ _ hl.ne']
        exact mul_le_mul_of_nonneg_right hC hD.le
      linarith only [hf i,hcost,hg,hD]
  · have hsmall : 1/(4*L) ≤ 1 :=
      (div_le_one h₄).mpr (by linarith only [hL])
    exact ⟨j,(mul_le_of_le_one_left hw.le hsmall).trans hs.1,hu,
      exchange_price h hn hd (hc i hji) hi hj hb⟩

end TetrominoDeposition.Ages.Diagram
