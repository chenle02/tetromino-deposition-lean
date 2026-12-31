/-
Le Chen. P:sh-chord A3, Chapter 20. Convert the two MarkRanges conclusions into tests for the
removed piece and the initial part of the expanded record. Adapted from Cell/IntervalTests and
RangeApplication.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Trim

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (WithinCost gridTime leftRate)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def bandsHold (ρ : Measure Film) (T : Time) (v : ℝ → ℝ)
    (o w R Z C A Y : ℝ) (S : ℝ → ℝ) :=
  ∀ s : Time, (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) → ∀ X : ℝ,
    ρ.real {f | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*Z) ∧
      (s:ℝ)*v w+C*A*S s < lineScore (frames f) (labels f) z
        (spanWindow 0 s) .output (o+w)} ≤ Y

def gridsHold (ρ : Measure Film) (T : Time) (v : ℝ → ℝ)
    (o a w R C A Y : ℝ) (S W : ℝ → ℝ) :=
  ∀ s : Time, (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) →
    ∀ j : ℕ, 0 < j → ((gridTime s j):ℝ) ∈ Icc (T:ℝ) (2*(T:ℝ)) →
    WithinCost ρ Y (fun f => markControl (frames f) f.val.2 v o a w
      (leftRate v w) C A R (S s) (W s) (W T) (gridTime s j) s j)

lemma band_cap {S : ℝ → ℝ} (hR : 10000 ≤ R) (hZ : 1 ≤ Z)
    (hb : bandsHold ρ T v o w R Z C A Y S)
    (hd : ((d+d:Time):ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ))) (b : ℝ) :
    WithinCost ρ Y (fun f => initialCap f (d+d) (o+w) b (2*(d:ℝ)*v w+C*A*S ((d+d:Time):ℝ)) R Z) := by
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
  rw [show spanWindow 0 (d+d) = initialWindow (d+d) by
    simp [spanWindow,initialWindow]]
  rw [show ((d+d:Time):ℝ) = 2*(d:ℝ) by simp [two_mul]] at hz' ⊢
  exact hz'

variable {S₀ W : ℝ → ℝ}

lemma cost_choice (hc : Inputs μ ρ frames labels)
    (hg : gridsHold ρ T v o a w R C A Y S₀ W)
    (hs : (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ))) (hi : i < j)
    (ht : t = gridTime s i) (hj : gridTime s j = T) (hl : t+s+l = T) :
    WithinCost ρ Y (fun f => pieceChoice f T t s l v o a w (R^4*S₀ s) (C*A*S₀ s)) := by
  subst T
  have he : ((gridTime s j):ℝ) ∈ Icc ((gridTime s j):ℝ) (2*((gridTime s j):ℝ)) :=
    ⟨le_rfl,by linarith [(gridTime s j).coe_nonneg]⟩
  apply (hg s hs j (by omega) he).mp
  filter_upwards [film_ready hc] with f hf
  exact choose_piece hf hi ht hl

lemma cost_trim (hc : Inputs μ ρ frames labels)
    (hg : gridsHold ρ T v o a w R C A Y S₀ W)
    (hb : bandsHold ρ T v o w R (W T) C A Y S₀) (hR : 10000 ≤ R)
    (hZ : 1 ≤ W T) (hd : ((d+d:Time):ℝ) ∈ Icc ((T:ℝ)/R) T) :
    WithinCost ρ (Y+Y) (fun f => trimBound f T d (o+w) (v w) (C*A*S₀ ((d+d:Time):ℝ))) := by
  have hu : ((T+(d+d):Time):ℝ) ∈ Icc (T:ℝ) (2*(T:ℝ)) := by
    rw [NNReal.coe_add]
    exact ⟨le_add_of_nonneg_right (d+d).coe_nonneg,by linarith [hd.2]⟩
  have hv := hg (T+(d+d)) ⟨(div_le_self T.coe_nonneg (by linarith : 1 ≤ R)).trans hu.1,
    hu.2⟩ 1 (by decide) (by simpa [gridTime] using hu)
  rw [show gridTime (T+(d+d)) 1 = T+(d+d) by simp [gridTime]] at hv
  have hz := band_cap hR hZ hb (d:=d) ⟨hd.1,by linarith [hd.2,T.coe_nonneg]⟩
    (leftRate v w*T)
  apply (hv.both hz).mp
  filter_upwards [film_ready hc,(late_mp hc (d+d)).quasiMeasurePreserving.ae (film_ready hc)]
    with f hf h'
  exact fun h => trim_film hf h' h.1 h.2

end TetrominoDeposition.Sh.Link.MarkReplace
