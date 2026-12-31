/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PartitionRangesTarget
public import TetrominoDeposition.Cell.PrescribedClosure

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

/-- Supporting slopes in physical coordinates. -/
def supportedAt (v : ℝ → ℝ) (b ν : ℝ) := ∀ w, v b+ν*(w-b) ≤ v w

lemma supported_mem (hs : supportedAt v b ν) (hL : 0 ≤ L) (hh : 0 ≤ h) (a : ℝ) :
    ν*L ∈ allowed v a L b h := by
  intro y _
  linarith only [mul_le_mul_of_nonneg_left (hs y) hL,hh]

lemma loss_room (hv : ConvexOn ℝ univ v) (hb : |b| < a)
    (hr : tiltLoss v a L X b < h) :
    ∃ d : ℝ, 0 < d ∧ X-d ∈ allowed v a L b h ∧ X+d ∈ allowed v a L b h := by
  have ha := (abs_nonneg b).trans_lt hb
  let I := tiltLoss v a L X b
  let d := (h-I)/(2*a)
  have hd : 0 < d := div_pos (sub_pos.mpr hr) (by positivity)
  have he : d*(2*a) = h-I := div_mul_cancel₀ _ (by positivity)
  have hi : X ∈ allowed v a L b I := (loss_iff hv ha).mpr le_rfl
  have h₁ := abs_lt.mp hb
  refine ⟨d,hd,?_,?_⟩
  · intro y hy
    have ht : b-y ≤ 2*a := by linarith only [h₁.2,hy.1]
    linarith only [hi y hy,he,mul_le_mul_of_nonneg_left ht hd.le]
  intro y hy
  have ht : y-b ≤ 2*a := by linarith only [h₁.1,hy.2]
  linarith only [hi y hy,he,mul_le_mul_of_nonneg_left ht hd.le]

lemma boundary_loss (hv : ConvexOn ℝ univ v) (hb : |b| < a)
    (hx : IsLeast (allowed v a L b h) X ∨ IsGreatest (allowed v a L b h) X) :
    tiltLoss v a L X b = h := by
  have hm : X ∈ allowed v a L b h := hx.elim And.left And.left
  refine le_antisymm ((loss_iff hv ((abs_nonneg b).trans_lt hb)).mp hm) ?_
  by_contra! hl
  obtain ⟨d,hd,hl,hr⟩ := loss_room hv hb hl
  rcases hx with hx|hx
  · exact (not_le.mpr (sub_lt_self X hd)) (hx.2 hl)
  exact (not_le.mpr (lt_add_of_pos_right X hd)) (hx.2 hr)

end Chord

end TetrominoDeposition.Cell
