/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.MoveDurations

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

lemma translate_estimate (hc : MarkedClocks α ρ frames flags)
    (hd : IntervalData ρ H v a w X R A r q C T)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hf : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (ht : t+s ≤ T) (hu : (T:ℝ)/R ≤ (u:ℝ)) (hU : (u:ℝ)*A^2000 ≤ (T:ℝ))
    (he : (d:ℝ) = (u:ℝ)*A^800) (hk : |(k:ℝ)| ≤ A^300*(⌈widthScale H v a w u r⌉₊:ℝ)) :
    let F := recordScore T w ∘ D
    let G := recordScore T w ∘ slideRecord t s k ∘ D
    let Q := P.prod (P.prod P)
    IdentDistrib G F P P ∧
      ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
        Q.real {ω | F' ω+(2*C+110)*A*heightScale H v a w d r <
          max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*r^(-q) := by
  obtain ⟨h₁,h₂,h₃⟩ := move_times hd.big hu hU he
  rw [hd.atTime] at h₁ h₂
  have hb := hd.frame u h₁
  have hg := hd.frame d h₂
  have ho := hd.ord
  have hh := (tp_pos hg.time _).trans_le hg.height
  have hr := zero_lt_one.trans_le hd.level
  have hR := zero_lt_one.trans_le ho.period
  have hw := gap_room hd.cvx hd.even ho.valid hd.slope hd.level hd.big hb.duration he
    hd.delta hb.widthLo
  obtain ⟨m,h₀,h₄,h₅⟩ := gap_integer hd.cvx hd.even hd.slope hg.duration hh hw hk
  have h₆ := hd.fresh d h₂ _ hh.le (le_mul_of_one_le_left hh.le (one_le_pow₀ ho.period))
  have hz : 1 ≤ widthScale H v a w T r := hd.atTime.symm ▸ hg.bigD
  have h₇ := cost_trim hc hd.grids hd.bands ho.ratio hz h₃
  have h₈ := compare_extension hc (add_tsub_cancel_of_le ht) h₆ (by positivity) h₀ h₄ h₅ h₇
  have h₉ := double_scale hd.cvx hd.even ho.valid hd.slope hd.level hg.duration
  rw [← NNReal.coe_add] at h₉
  have hu' := translate_cost_bound hd.constant ho.big hh h₉
  apply lift_translation (m:=m) hc hj hf
  refine (h₈.relax (absorb_period ho.ratio (by positivity) (by norm_num) (by norm_num))).mp ?_
  exact Eventually.of_forall fun _ h => le_trans h (add_le_add_right hu' _)

end Chord

end TetrominoDeposition.Cell
