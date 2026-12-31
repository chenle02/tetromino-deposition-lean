/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailShift
public import TetrominoDeposition.Cell.MeanTailCenter

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma invert {p A B x q : ℝ} (hp : 0 ≤ p) (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < x) (hq : 0 < q) (h : x*p^(1/q)/B ≤ A⁻¹) :
    p ≤ (B/(A*x))^q := by
  have h₁ : x*p^(1/q) ≤ A⁻¹*B := (div_le_iff₀ hb).mp h
  have h₂ : p^(1/q) ≤ B/(A*x) := by
    apply (le_div_iff₀ (by positivity : 0 < A*x)).mpr
    calc
      _ = A*(x*p^(1/q)) := by ring
      _ ≤ A*(A⁻¹*B) := by gcongr
      _ = B := by rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  exact (show p = (p^(1/q))^q by
    rw [← Real.rpow_mul hp,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity) h₂ hq.le)

lemma at_mean (hB : Controlled B ε) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hs : 0 < S) (hr : B S = S) (ha : 1 ≤ A) (hq : 16 ≤ q)
    (hi : Integrable X P)
    (ht : ∀ y : ℝ, 0 < y → y*(P.real {ω | y < |X ω-b|})^(1/q)/B y ≤ A⁻¹) :
    let m := ∫ ω, X ω ∂P
    Integrable (fun ω => (X ω-m)^4) P ∧
    (∫ ω, (X ω-m)^4 ∂P) ≤ (10*A⁻¹*S)^4 ∧
    ∀ x : ℝ, 0 < x →
      x*(P.real {ω | x < |X ω-m|})^(1/q)/B x ≤ 10*A^(-1+ε) := by
  intro m
  have ha' := zero_lt_one.trans_le ha
  have hq' : 0 < q := by linarith
  have hl : 0 < S/A := by positivity
  have hu (x : ℝ) (hx : S/A ≤ x) :
      P.real {ω | x < |X ω-b|} ≤ (S/A/x)^8 := by
    have hp := hl.trans_le hx
    have hb := zero_lt_one.trans_le (hB.lower x hp)
    exact (invert measureReal_nonneg ha' hb hp hq' (ht _ hp)).trans
      (eighth hB he' hs hr ha hq hx)
  obtain ⟨hj,hj'⟩ := fourth hi hl hu
  have hm : |m-b| ≤ 3*(S/A) := gap hi hl hj hj'
  obtain ⟨hk,hk'⟩ := recenter hi hl hj hj' hm
  refine ⟨hk,?_,fun _ hx => moved hB hs hr ha he hq' ht hm hx⟩
  rwa [mul_assoc,← div_eq_inv_mul]

end MeanTail

end TetrominoDeposition.Cell
