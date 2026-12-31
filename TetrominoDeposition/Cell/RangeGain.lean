/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeMidpoint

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

def tiltGain (v : ℝ → ℝ) (b w L X : ℝ) := (w-b)*X-L*(v w-v b)

lemma boundary_gain (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hp : 1 ≤ p) (hp' : p ≤ R^4)
    (hx : IsLeast (allowed v a L b (p*h)) X ∨ IsGreatest (allowed v a L b (p*h)) X) :
    let w := centreTest v a L X (h/4)
    rangeSlope v a b L h R w ∧ p*h-h/4 ≤ tiltGain v b w L X := by
  intro w
  obtain ⟨hw,hi⟩ := range_midpoint hv hf hb hL hh hr hp hp' (hx.elim And.left And.left)
  have ht := boundary_loss hv hb hx
  refine ⟨hw,?_⟩
  change tiltLoss v a L X w ≤ h/4 at hi
  unfold tiltLoss objective at hi ht
  unfold tiltGain
  linarith only [hi,ht]

lemma support_gain (hs : supportedAt v b ν) (hL : 0 ≤ L)
    (hg : 0 < tiltGain v b w L X) : 0 < (w-b)*(X-ν*L) := by
  unfold tiltGain at hg
  linarith only [hg,mul_le_mul_of_nonneg_left (hs w) hL]

lemma gain_outside (hs : supportedAt v b ν) (hL : 0 ≤ L) (hg : 0 < tiltGain v b w L X)
    (hy : (Y ≤ X ∧ X ≤ ν*L) ∨ (ν*L ≤ X ∧ X ≤ Y)) :
    tiltGain v b w L X ≤ tiltGain v b w L Y := by
  have hi := support_gain hs hL hg
  unfold tiltGain
  refine sub_le_sub ?_ le_rfl
  rcases hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hn : w-b ≤ 0 := by
      by_contra! h
      exact (not_le.mpr hi) (mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr h₂))
    exact mul_le_mul_of_nonpos_left h₁ hn
  have hn := pos_of_mul_pos_left hi (sub_nonneg.mpr h₁)
  exact mul_le_mul_of_nonneg_left h₂ hn.le

end Chord

end TetrominoDeposition.Cell
