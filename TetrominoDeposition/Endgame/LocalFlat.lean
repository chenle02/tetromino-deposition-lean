/-
Le Chen. Pay for using the flat maximizing start in the independent profile. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*}
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

lemma gain_lower (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) :
    -(band A * z * D.width t) ≤ 4*A*D.B t * D.gain s y w := by
  obtain ⟨⟨cs,i,j⟩,hp,he⟩ := (full_max hw.1 (D.A w.1) s y 0).1
  have hs : distance i y ≤ z * D.width (2*t) :=
    Classical.byContradiction fun h => hw.2.2.2.2 ⟨_,hp,he,h⟩
  have hl := (abs_le.mp hw.2.2.2.1).1
  rw [← he] at hl
  have h := (full_max hw.1 (D.A w.1) s y w.2).2
    (mem_image_of_mem _ hp)
  change -(z * D.B (2*t)) ≤ (0:ℝ) + (j:ℝ) - (s:ℝ) * D.v at hl
  change w.2 i + (j:ℝ) ≤ _ at h
  have hb := ht.1
  have hD : 0 ≤ D.B (2*t) := zero_le_one.trans ht.2.2.1
  have hd : distance i y ≤ z*(A * D.B t)^2 := hs.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD ht.2.2.2 2) (by positivity))
  have hf : -(z * (A * D.B t)) + (w.2 i - w.2 y) ≤ D.gain s y w := by
    unfold LocalData.gain
    linarith only [hl,h,mul_le_mul_of_nonneg_left ht.2.2.2 (show 0 ≤ z by positivity)]
  have hx := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity :
    0 ≤ 4*A*D.B t)).trans (hw.2.1 i)
  unfold band LocalData.width
  linarith only [hd,hx,mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*A*D.B t by positivity)]

lemma winner_bound (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) {p : Trail}
    (hp : p ∈ routes (D.N w.1) (marks (D.A w.1)) 0 s y)
    (he : Endgame.offer w.2 p = height (D.N w.1) (D.A w.1) s y w.2) :
    4*A*D.B t * D.gain s y w + distance p.2.1 y ≤ band A * z * D.width t := by
  have hl := later_cost hA ht hz hw (show (0:Time) ≤ s from bot_le)
    (i := p.2.1) (j := p.2.2) ⟨p.1,hp⟩
  unfold LocalData.gain
  rw [← he]
  simp only [NNReal.coe_zero,sub_zero] at hl
  unfold Endgame.offer
  linarith only [hl]

end TetrominoDeposition.Endgame
