/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SiteCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

def SiteTail (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (a C q : ℝ) :=
  ∀ l : Time, 1 ≤ (l:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ, ∀ e : ℝ, 0 < e →
    P.real {ω | e < |scoreError P N M l w z ω|} ≤
      (C*longScale (1/1000) l/e)^(10000*q+2)

lemma small_site_tail (hc : MarkedClocks α P N M) (ht : 1 ≤ T)
    (hq : 8 ≤ q) (hl : 1 ≤ (l:ℝ)) (hs : (l:ℝ) ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hC : C ≤ tp T 1) (hC' : 0 < C) (he : e = pieceTolerance L (A*h) l)
    (hw : |w| < a) (hf : SiteTail P N M a C q)
    (hcase : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e) (t : Time) (z : ℤ) :
    P.real (terminalHigh N M (velocity P N (marks ∘ M)) t l w (p*e) z)*p^2 ≤ T^(-15*q) := by
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hp
  have h₃ := zero_lt_one.trans_le hA
  have h₄ := (tp_pos ht _).trans_le hh
  have ht' : 0 < e := he.symm ▸ tolerance_pos (mul_pos h₃ h₄) h₁ (h₁.trans_le hs)
  have hu := site_factor ht hl hs hL hh hA hp hC he hcase
  have h₅ := (tail_at_site hc t l w (p*e) z).trans (hf l hl w hw z _ (mul_pos h₂ ht'))
  refine (mul_le_mul_of_nonneg_right h₅ (sq_nonneg p)).trans
    (site_cost ht hq ?_ hu.1 h₂.le hu.2)
  unfold longScale
  positivity

end Chord

end TetrominoDeposition.Cell
