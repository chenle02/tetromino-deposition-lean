/-
Le Chen. P:sh-chord A3, Chapter 20. L:power-translate (Chapter 14). At the longer scale one integer
m works simultaneously for the displacements m, m+k and m-k. Adapted from Cell/GapPowers and
GapRoom. -/
module

public import TetrominoDeposition.Sh.MarkRanges.Window
public import TetrominoDeposition.Cell.GapRoom

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell Cell.Chord

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

lemma double_scale_convex (hv : ConvexOn ℝ univ v)
    (hH : H.Valid) (hb : |w| < a) (hr : 1 ≤ r) (hs : 1 ≤ X) :
    heightScale H v a w (X+X) r ≤ 2*heightScale H v a w X r := by
  have hp := zero_lt_one.trans_le hs
  have hl : X ≤ X+X := by linarith
  have he := (Slope.envelope_ratios hH hv hb hs hr hl).1
  have hg := Real.rpow_le_rpow_of_exponent_ge (div_pos hp (hp.trans_le hl))
    ((div_le_one (hp.trans_le hl)).mpr hl) hH.room
  rw [Real.rpow_one] at hg
  have hx := zero_lt_one.trans_le (Slope.scale_solution hH hv hb (hs.trans hl) hr).1
  have ht : (1:ℝ)/2 ≤ X/(X+X) := (div_le_div_iff₀ (by norm_num) (hp.trans_le hl)).mpr
    (by linarith)
  linarith only [(le_div_iff₀ hx).mp (ht.trans (hg.trans he))]

lemma gap_room_convex (hv : ConvexOn ℝ univ v)
    (hH : H.Valid) (hb : |w| < a) (hr : 1 ≤ r)
    (hA : 2 ≤ A) (hx : 1 ≤ X) (hd : L = X*A^800) (hδ : H.δ ≤ 1/10000)
    (hW : 1 ≤ widthScale H v a w X r) :
    4*(A^300*(⌈widthScale H v a w X r⌉₊:ℝ)+1) ≤ widthScale H v a w L r := by
  have hl : X ≤ L := by
    rw [hd]
    exact le_mul_of_one_le_right (zero_le_one.trans hx) (one_le_pow₀ (by linarith : 1 ≤ A))
  obtain ⟨_,h₁,_,h₂⟩ := Slope.envelope_ratios hH hv hb hx hr hl
  exact gap_expansion hA hW (Slope.scale_width_pos hH hv hb (hx.trans hl) hr)
    (h₂.trans (h₁.trans (gap_shrink hA hx hd hδ)))

lemma gap_integer_convex (hv : ConvexOn ℝ univ v)
    (hb : |w| < a) (hL : 1 ≤ L) (hh : 0 < h)
    (hg : 4*(B+1) ≤ width v a L w h) (hk : |(k:ℝ)| ≤ B) :
    ∃ m : ℤ, tiltLoss v a L m w ≤ h ∧ tiltLoss v a L ((m:ℝ)+k) w ≤ h ∧
      tiltLoss v a L ((m:ℝ)-k) w ≤ h := by
  let I := allowed v a L w h
  let X := (sInf I+sSup I)/2
  let m := ⌊X⌋
  have h₀ := (abs_nonneg _).trans hk
  have h₁ : (m:ℝ) ≤ X := Int.floor_le X
  have h₂ : X < (m:ℝ)+1 := Int.lt_floor_add_one X
  change 4*(B+1) ≤ sSup I-sInf I at hg
  have hu (z : ℝ) (hz : |z| ≤ B) : tiltLoss v a L ((m:ℝ)+z) w ≤ h := by
    rw [← loss_iff hv ((abs_nonneg _).trans_lt hb),
      Slope.allowed_interval hv hb (zero_lt_one.trans_le hL) hh]
    obtain ⟨ha,hb⟩ := abs_le.mp hz
    change sInf I ≤ (m:ℝ)+z ∧ (m:ℝ)+z ≤ sSup I
    unfold X at h₁ h₂
    constructor <;> linarith only [h₀,h₁,h₂,hg,ha,hb]
  exact ⟨m,by simpa using hu 0 (by simpa using h₀),hu k hk,
    by simpa only [sub_eq_add_neg] using hu (-k) (by simpa using hk)⟩

end TetrominoDeposition.Sh.Link.MarkReplace
