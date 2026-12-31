/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma clip_uniform (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → Catalogue)
    (Φ : Catalogue → ℝ) (t s h l : Time) (hb : 0 ≤ B) (x : Catalogue) :
    |clippedChild P D Φ t s h l B x| ≤ 2*B := by
  let V := trimScore B ∘ retained P D Φ t s h l
  have hv : ∀ y, |V y| ≤ B := fun y =>
    (trim_bound B _).trans_eq (abs_of_nonneg hb)
  have ha : |intervalReadMean P D V t s x| ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ:=P)
      (f:=fun ω => V (renewPiece t s x (D ω))) (C:=B)
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hv _)
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one,intervalReadMean] using he
  exact (abs_sub _ _).trans ((add_le_add (hv x) ha).trans_eq (two_mul B).symm)

lemma shifts_pos (L : ℕ) : 0 < ((shifts L).card:ℝ) := by
  have h : 0 ∈ shifts L := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  exact_mod_cast Finset.card_pos.mpr ⟨0,h⟩

lemma slide_bound {Z : Catalogue → ℝ} (hz : ∀ y, |Z y| ≤ B)
    (t s : Time) (W L : ℕ) (x : Catalogue) :
    |averageSlide Z t s W L x| ≤ B := by
  rw [averageSlide,abs_div,abs_of_pos (shifts_pos L),div_le_iff₀ (shifts_pos L)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he := Finset.sum_le_sum (s:=shifts L) (fun k _ =>
    hz (slideRecord t s (-(k*(W:ℤ))) x))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm B] using he

end Chord

end TetrominoDeposition.Cell
