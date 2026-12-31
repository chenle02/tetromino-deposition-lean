/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeSlopes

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

lemma range_midpoint (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hp : 1 ≤ p) (hp' : p ≤ R^4) (hx : X ∈ allowed v a L b (p*h)) :
    let w := centreTest v a L X (h/4)
    rangeSlope v a b L h R w ∧ tiltLoss v a L X w ≤ h/4 := by
  intro w
  have ha := (abs_nonneg b).trans_lt hb
  have hp₀ := zero_lt_one.trans_le hp
  have h₀ : 0 < h/4 := by positivity
  let J := nearSlopes v a L X (h/4)
  have hl : sInf J < sSup J := sub_pos.mp (level_length hv ha hL h₀ X)
  have hw : w = (sInf J+sSup J)/2 := rfl
  have hm : w ∈ J := by
    rw [show J = Icc (sInf J) (sSup J) from near_interval hv ha hL h₀ X]
    exact ⟨by linarith,by linarith⟩
  have hi := middle_comparison hv ha hL h₀ hb (mul_pos hp₀ hh).le hx w
    ⟨by change sInf J + (sSup J - sInf J)/4 ≤ w; linarith only [hl,hw],
     by change w ≤ sSup J - (sSup J - sInf J)/4; linarith only [hl,hw]⟩
  have he : edgeDist a b ≤ 20*(1+p)*edgeDist a w := by
    refine (mul_le_mul_iff_left₀ hh).mp ?_
    have hn : 0 ≤ edgeDist a w :=
      le_min zero_le_one (sub_nonneg.mpr (abs_le.mpr hm.1))
    linarith only [hi.1,mul_nonneg hn hh.le]
  have he' : 0 < edgeDist a w := pos_of_mul_pos_right
    ((edge_pos hb).trans_le he) (by positivity)
  have hw' := sub_pos.mp (he'.trans_le (min_le_right _ _))
  have hb' := range_multiple hr hp'
  refine ⟨⟨hw',he.trans (mul_le_mul_of_nonneg_right (by linarith) he'.le),?_⟩,
    sub_le_iff_le_add'.mpr hm.2⟩
  obtain ⟨h₁,h₂⟩ := allowed_endpoints hv hf hw' hL h₀
  have h₃ := width_pair hv hf hb hL (by positivity : 0 < 9*(p*h+h/4))
    (hi.2 h₁.1) (hi.2 h₂.1)
  have h₄ : 9*(p*h+h/4) ≤ 513*(p*h+h) := by
    linarith only [hh,mul_pos hp₀ hh]
  have h₅ := width_mono hv hf hb hL (by positivity) le_rfl h₄
  have h₆ := enlarge_width hv hf hb hL hh (mul_pos hp₀ hh).le
  rw [mul_div_cancel_right₀ _ hh.ne'] at h₆
  have h₇ := (div_pos hh ha).le.trans (width_lower hv hf hb hL hh)
  have h₈ : width v a L w (h/4) ≤ 513*(1+p)*width v a L b h :=
    h₃.trans (h₅.trans h₆)
  linarith only [widen_four hv hf hw' hL hh,h₈,mul_le_mul_of_nonneg_right hb' h₇]

end Chord

end TetrominoDeposition.Cell
