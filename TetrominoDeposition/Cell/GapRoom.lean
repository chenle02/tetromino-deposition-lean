/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GapPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma gap_room (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hH : H.Valid) (hb : |w| < a) (hr : 1 ≤ r)
    (hA : 2 ≤ A) (hx : 1 ≤ X) (hd : L = X*A^800) (hδ : H.δ ≤ 1/10000)
    (hW : 1 ≤ widthScale H v a w X r) :
    4*(A^300*(⌈widthScale H v a w X r⌉₊:ℝ)+1) ≤ widthScale H v a w L r := by
  have hl : X ≤ L := by
    rw [hd]
    exact le_mul_of_one_le_right (zero_le_one.trans hx) (one_le_pow₀ (by linarith : 1 ≤ A))
  obtain ⟨_,h₁,_,h₂⟩ := envelope_ratios hH hv hf hb hx hr hl
  exact gap_expansion hA hW (scale_width_pos hH hv hf hb (hx.trans hl) hr)
    (h₂.trans (h₁.trans (gap_shrink hA hx hd hδ)))

lemma gap_integer (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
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
      allowed_interval hv hf hb (zero_lt_one.trans_le hL) hh]
    obtain ⟨ha,hb⟩ := abs_le.mp hz
    change sInf I ≤ (m:ℝ)+z ∧ (m:ℝ)+z ≤ sSup I
    unfold X at h₁ h₂
    constructor <;> linarith only [h₀,h₁,h₂,hg,ha,hb]
  exact ⟨m,by simpa using hu 0 (by simpa using h₀),hu k hk,
    by simpa only [sub_eq_add_neg] using hu (-k) (by simpa using hk)⟩

end Chord

end TetrominoDeposition.Cell
