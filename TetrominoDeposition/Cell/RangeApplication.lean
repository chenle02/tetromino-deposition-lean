/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.IntervalTests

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

variable {S₀ W : ℝ → ℝ}

lemma cost_choice (hc : MarkedClocks α ρ frames flags)
    (hg : gridsHold ρ T v a w R C A Y S₀ W)
    (hs : (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ))) (hi : i < j)
    (ht : t = gridTime s i) (hj : gridTime s j = T) (hl : t+s+l = T) :
    WithinCost ρ Y (fun f => pieceChoice f T t s l v a w (R^4*S₀ s) (C*A*S₀ s)) := by
  subst T
  have he : ((gridTime s j):ℝ) ∈ Icc ((gridTime s j):ℝ) (2*((gridTime s j):ℝ)) :=
    ⟨le_rfl,by linarith [(gridTime s j).coe_nonneg]⟩
  apply (hg s hs j (by omega) he).mp
  filter_upwards [film_ready hc] with f hf
  exact choose_piece hf hi ht hl

lemma cost_trim (hc : MarkedClocks α ρ frames flags)
    (hg : gridsHold ρ T v a w R C A Y S₀ W)
    (hb : bandsHold ρ T v w R (W T) C A Y S₀) (hR : 10000 ≤ R)
    (hZ : 1 ≤ W T) (hd : ((d+d:Time):ℝ) ∈ Icc ((T:ℝ)/R) T) :
    WithinCost ρ (Y+Y) (fun f => trimBound f T d w (v w) (C*A*S₀ ((d+d:Time):ℝ))) := by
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

end Chord

end TetrominoDeposition.Cell
