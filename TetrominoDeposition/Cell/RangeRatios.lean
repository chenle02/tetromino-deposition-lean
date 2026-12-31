/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ExceptionalSet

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

variable {J W η ρ z₀ : ℝ}

lemma width_step (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hH : H.Valid) (hb : |b| < a) (hr : 1 ≤ r)
    (hs : 1 ≤ X) (hl : X ≤ L) (hC : L ≤ C*X) :
    let W := widthScale H v a b
    W X r ≤ W L r ∧ W L r ≤ C*W X r := by
  intro W
  have hp := zero_lt_one.trans_le hs
  have hl' := hp.trans_le hl
  obtain ⟨_,h₁,h₂,h₃⟩ := envelope_ratios hH hv hf hb hs hr hl
  have h₄ := Real.rpow_le_one (div_pos hp hl').le ((div_le_one hl').mpr hl)
    (by linarith only [hH.room,hH.hε] : 0 ≤ (1:ℝ)/2-H.δ)
  have hw : 0 < W L r := scale_width_pos hH hv hf hb (hs.trans hl) hr
  refine ⟨(div_le_one hw).mp (h₃.trans (h₁.trans h₄)),?_⟩
  have hc : 0 < C := pos_of_mul_pos_left (hl'.trans_le hC) hp.le
  have h₅ : 1/C ≤ X/L := (div_le_div_iff₀ hc hl').mpr (by linarith only [hC])
  have h₆ := (div_le_div_iff₀ hc hw).mp (h₅.trans h₂)
  linarith only [h₆]

lemma range_ratios (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hH : H.Valid) (hb : |b| < a) (hr : 1 ≤ r)
    (ht : 1 ≤ T) (hR : 1 ≤ R) (hs : 1 ≤ L) (hl : L ∈ Icc (T/R) (2*T)) :
    let W := widthScale H v a b
    W L r ≤ 2*W T r ∧ W T r ≤ R*W L r := by
  intro W
  have hp := zero_lt_one.trans_le hR
  have hw : 0 < W T r := scale_width_pos hH hv hf hb ht hr
  rcases le_total L T with h|h
  · obtain ⟨hi,hj⟩ := width_step hv hf hH hb hr hs h
      (show T ≤ R*L by rw [mul_comm]; exact (div_le_iff₀ hp).mp hl.1)
    exact ⟨hi.trans (le_mul_of_one_le_left hw.le (by norm_num)),hj⟩
  obtain ⟨hi,hj⟩ := width_step hv hf hH hb hr ht h hl.2
  exact ⟨hj,hi.trans (le_mul_of_one_le_left (hw.le.trans hi) hR)⟩

end Chord

end TetrominoDeposition.Cell
