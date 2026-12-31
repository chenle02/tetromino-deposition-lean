/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeGain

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

/-- Test the two ends of a sublevel interval of the loss. -/
def levelPair (v : ℝ → ℝ) (a b L h p : ℝ) : Finset ℝ :=
  let J := allowed v a L b (p*h)
  {centreTest v a L (sInf J) (h/4),centreTest v a L (sSup J) (h/4)}

lemma level_pair (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hs : supportedAt v b ν) (hp : 1 ≤ p) (hp' : p ≤ R^4) :
    let F := levelPair v a b L h p
    (∀ w ∈ F, rangeSlope v a b L h R w) ∧
    ∀ Y, (∀ w ∈ F, tiltGain v b w L Y < p*h-h/4) → Y ∈ allowed v a L b (p*h) := by
  intro F
  have he := mul_pos (zero_lt_one.trans_le hp) hh
  obtain ⟨hl,hu⟩ := allowed_endpoints hv hf hb hL he
  have h₁ := boundary_gain hv hf hb hL hh hr hp hp' (.inl hl)
  have h₂ := boundary_gain hv hf hb hL hh hr hp hp' (.inr hu)
  have h₃ : 0 < p*h-h/4 := by linarith only [hh,le_mul_of_one_le_left hh.le hp]
  constructor
  · intro w hw
    simp only [F,levelPair,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact h₁.1
    exact h₂.1
  intro Y hy
  have hm := supported_mem hs hL.le he.le a
  rw [allowed_interval hv hf hb hL he]
  constructor
  · by_contra! h
    have hi := gain_outside hs hL.le (h₃.trans_le h₁.2) (.inl ⟨h.le,hl.2 hm⟩)
    exact (not_lt.mpr (h₁.2.trans hi)) (hy _ (by simp [F,levelPair]))
  by_contra! h
  have hi := gain_outside hs hL.le (h₃.trans_le h₂.2) (.inr ⟨hu.2 hm,h.le⟩)
  exact (not_lt.mpr (h₂.2.trans hi)) (hy _ (by simp [F,levelPair]))

end Chord

end TetrominoDeposition.Cell
