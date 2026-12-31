/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmTrim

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

def bandsHold (ρ : Measure Film) (T : Time) (v : ℝ → ℝ)
    (w R Z C A Y : ℝ) (S : ℝ → ℝ) :=
  ∀ s : Time, (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) → ∀ X : ℝ,
    ρ.real {f | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*Z) ∧
      (s:ℝ)*v w+C*A*S s < lineScore (frames f) (marks (flags f)) z
        (spanWindow 0 s) .output w} ≤ Y

def gridsHold (ρ : Measure Film) (T : Time) (v : ℝ → ℝ)
    (a w R C A Y : ℝ) (S W : ℝ → ℝ) :=
  ∀ s : Time, (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) →
    ∀ j : ℕ, 0 < j → ((gridTime s j):ℝ) ∈ Icc (T:ℝ) (2*(T:ℝ)) →
    WithinCost ρ Y (fun f => partitionControl (frames f) f.val.2 v a w
      (leftRate v w) C A R (S s) (W s) (W T) (gridTime s j) s j)

lemma marks_flags (f : Film) : marks (flags f) = f.val.2 :=
  funext fun p => (f.property.2 p).symm

lemma band_cap {S : ℝ → ℝ} (hR : 10000 ≤ R) (hZ : 1 ≤ Z)
    (hb : bandsHold ρ T v w R Z C A Y S)
    (hd : ((d+d:Time):ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ))) (b : ℝ) :
    WithinCost ρ Y (fun f => initialCap f (d+d) w b (2*(d:ℝ)*v w+C*A*S ((d+d:Time):ℝ)) R Z) := by
  apply le_trans _ (hb (d+d) hd (b-R^4*Z))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro f hf
  unfold initialCap at hf
  push Not at hf
  obtain ⟨z,hz,hz'⟩ := hf
  have he : 2*R^4 ≤ R^8 := by
    have : 2 ≤ R^4 := le_trans (by norm_num : (2:ℝ) ≤ 10000^4)
      (pow_le_pow_left₀ (by norm_num) hR _)
    nlinarith only [this,sq_nonneg (R^4-2)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  refine ⟨z,⟨by linarith,by linarith [mul_le_mul_of_nonneg_right he (zero_le_one.trans hZ)]⟩,?_⟩
  rw [marks_flags,show spanWindow 0 (d+d) = initialWindow (d+d) by
    simp [spanWindow,initialWindow]]
  rw [show ((d+d:Time):ℝ) = 2*(d:ℝ) by simp [two_mul]] at hz' ⊢
  exact hz'

end Chord

end TetrominoDeposition.Cell
