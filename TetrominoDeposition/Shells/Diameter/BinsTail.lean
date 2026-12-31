/-
Le Chen. `Bins` from tails of the excess at the levels 1, 2, .... Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ExcessDef
public import TetrominoDeposition.Shells.Diameter.Levels
public import TetrominoDeposition.Shells.PanelShiftTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

lemma excess_move (H : PanelShift) {X Y : AxisZ} {a a₂ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) {b v w z u : ℝ}
    (hX : Excess b v w a t z u X) : Excess b v w a₂ t z u Y := by
  obtain ⟨p, hp, hz, hu⟩ := hX
  obtain ⟨q, hq, hs, hf, -, hr, hd⟩ := H X Y a a₂ t ht h p hp
  refine ⟨q, hq, by rwa [hs], ?_⟩
  simpa only [History.displacement, History.cost, hs, hf, hr, hd] using hu

lemma excess_iff (H : PanelShift) {X Y : AxisZ} {a a₂ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) {b v w z u : ℝ} :
    Excess b v w a t z u X ↔ Excess b v w a₂ t z u Y :=
  ⟨excess_move H ht h, excess_move H ht fun s hs z => (h s hs z).symm⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ}

theorem bins_of_tail (H : PanelShift) (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    {C s t₁ : ℝ} (hC : 0 < C) (hs : 0 < s) (h₁ : S.t₀ ≤ t₁) (h0 : 0 ≤ t₁)
    (ht : ∀ t, t₁ ≤ t → ∀ a z : ℝ, ∀ n : ℕ,
      P.real {ω | Excess (S.B t) v (S.W t) a t z (n+1) (f ω)} ≤ C * Real.exp (-(2*s*(n+1)))) :
    Bins P f S v := by
  have hq : 0 < 1 - Real.exp (-s) := by
    have := Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)
    linarith
  have hK : 0 < levelBound C s := by unfold levelBound; positivity
  refine ⟨s, levelBound C s, t₁, hs, hK, h₁, fun t h a z => ?_⟩
  choose A hA using fun n : ℕ => excess_reader (S.B t) v (S.W t) a t z (n+1)
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have htail : ∀ n : ℕ, (P.map f).real (A n) ≤ C * Real.exp (-(2*s*(n+1))) := fun n => by
    refine le_trans (le_of_eq ?_) (ht t h a z n)
    rw [map_measureReal_apply hf (hA n).1]
    refine measureReal_congr ?_
    filter_upwards [hr] with ω hω using (hA n).2 _ hω
  obtain ⟨hi, hb, hae⟩ := levels (fun n => (hA n).1) hC hs htail
  refine ⟨levelVar s A, levelVar_meas s fun n => (hA n).1, ?_, hi, hb, ?_⟩
  · intro X Y hX hY hXY
    refine levelVar_congr s fun n => ((hA n).2 X hX).trans (Iff.trans ?_ ((hA n).2 Y hY).symm)
    exact excess_iff H (h0.trans h) fun r hr z =>
      hXY (a+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ z (mem_univ _)
  · filter_upwards [ae_of_ae_map hf.aemeasurable hae, hr] with ω hω hreg
    refine ⟨zero_le_one.trans (one_le_levelVar hs A _), fun p hp hz => ?_⟩
    have := hω (|(p.displacement:ℝ)| / (2*S.W t) - p.cost v / S.B t)
      fun n hn => ((hA n).2 _ hreg).mpr ⟨p, hp, hz, hn⟩
    linarith

end TetrominoDeposition.Shells.Diameter
