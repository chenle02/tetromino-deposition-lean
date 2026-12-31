/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.IntervalData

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

lemma resample_estimate (hc : MarkedClocks α ρ frames flags)
    (hd : IntervalData ρ H v a w X R A r q C T)
    (hs : (T:ℝ)/R ≤ (s:ℝ)) (hi : i < j) (hj : (j:Time)*s = T)
    {U V : Ω → Catalogue} {J K : Ω → Film}
    (hJ : MeasurePreserving J P ρ) (hK : MeasurePreserving K P ρ)
    (hJ' : ∀ᵐ ω ∂P, tape (J ω) = U ω) (hK' : ∀ᵐ ω ∂P, tape (K ω) = V ω)
    (he : ∀ᵐ ω ∂P, clipRecord 0 (gridTime s i) (U ω) = clipRecord 0 (gridTime s i) (V ω) ∧
      clipRecord (gridTime s i+s) (T-(gridTime s i+s)) (U ω) =
        clipRecord (gridTime s i+s) (T-(gridTime s i+s)) (V ω)) :
    P.real {ω | (2*C+110)*A*heightScale H v a w s r <
      |recordScore T w (U ω)-recordScore T w (V ω)|} ≤ R^(-(11000:ℝ))*r^(-q) := by
  obtain ⟨h₁,h₂⟩ := grid_duration hi hj
  have h₃ : (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) :=
    ⟨hs,by linarith [NNReal.coe_le_coe.mpr h₁,T.coe_nonneg]⟩
  have ht := add_tsub_cancel_of_le h₂
  have hp := cost_choice hc hd.grids h₃ hi rfl hj ht
  rw [hd.atTime] at h₃
  have hf := hd.frame s h₃
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le hd.ord.big
  have hR := zero_lt_one.trans_le hd.ord.period
  have hr := zero_lt_one.trans_le hd.level
  have hu := hd.fresh s h₃ _ (by positivity) le_rfl
  have hb := refresh_bound hc ht hu (by positivity) hp
  have hj' := lift_coupling hc ht hb hJ hK hJ' hK' he
  rw [← within_score]
  refine (hj'.relax (absorb_period hd.ord.ratio (by positivity)
    (by norm_num) (by norm_num))).mp ?_
  exact Eventually.of_forall fun ω hω =>
    le_trans hω (by linarith only [mul_pos hA hh])

end Chord

end TetrominoDeposition.Cell
