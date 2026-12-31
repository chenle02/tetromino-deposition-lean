/-
Le Chen. The bin penalty with constants chosen before the realization. The proof is that
of `bins_of_tail` and `physicalBins` (H04) with the constants displayed. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinsClosure
public import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Graphical (Counts Time)
open Variables (Scales)
open Diameter

universe u

/-- `Diameter.Bins` with its constants displayed. -/
def BinsWith {Ω : Type*} [MeasurableSpace Ω] (τ C t₁ : ℝ) (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
    ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
      Integrable (fun X => Real.exp (τ*Z X)) (P.map f) ∧
      (∫ X, Real.exp (τ*Z X) ∂P.map f) ≤ C ∧
      ∀ᵐ ω ∂P, 0 ≤ Z (f ω) ∧
        ∀ p : History, panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z + S.W t) →
          |(p.displacement:ℝ)| / (2*S.W t) - Z (f ω) ≤ p.cost v / S.B t

lemma binsWith_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {S : Scales} {v : ℝ}
    (H : PanelShift) (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    {C s t₁ : ℝ} (hC : 0 < C) (hs : 0 < s) (h0 : 0 ≤ t₁)
    (ht : ∀ t, t₁ ≤ t → ∀ a z : ℝ, ∀ n : ℕ,
      P.real {ω | Excess (S.B t) v (S.W t) a t z (n+1) (f ω)} ≤ C * Real.exp (-(2*s*(n+1)))) :
    BinsWith s (levelBound C s) t₁ P f S v := by
  intro t h a z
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

lemma uniform_bins {α : unitInterval} (hα : 0 < α) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) {t₀ C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} (hm : MarkedClocks α P N B)
    (hI : Cell.IntervalPenalty P N B (v 0) S.B t₀ C c) :
    BinsWith (c/2) (levelBound C (c/2)) (max S.t₀ t₀) (P.prod P)
      (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0) := by
  let h := Cell.stored N B
  have hs : Measurable h := Cell.stored_meas hm
  have hf : Measurable (Prod.map h h) := hs.prodMap hs
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map h h w) :=
    (lineInput.{u}.2.2 α hα Ω P N B hm).mono fun _ k => k.1
  have h1 := hS.t₀_ge
  have M : PanelShift := panelShift
  refine binsWith_of_tail (t₁ := max S.t₀ t₀) (C := C) (s := c/2) M hf hr hC (by positivity)
    (by linarith [le_max_left S.t₀ t₀]) fun t ht a z n => ?_
  have ht0 : 0 < t := by linarith [le_max_left S.t₀ t₀]
  have hB := hS.pos t ht0
  obtain ⟨K, -, hK, hP⟩ := axisShift.{u}
  have mp := (hP α Ω P N B hm (a+t) 0).1
  obtain ⟨A, hA⟩ := excess_reader (S.B t) (v 0) (S.W t) (-t) t z (n+1)
  have hmu : (P.prod P).map (Prod.map h h) = (P.map h).prod (P.map h) :=
    (Measure.map_prod_map P P hs hs).symm
  have e1 : {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (fun w => K (a+t) 0 (Prod.map h h w)) ⁻¹' A := by
    filter_upwards [hr] with w hw
    have hk := hK (a+t) 0 _ hw
    refine Iff.trans ?_ (hA.2 _ hk.1).symm
    refine excess_iff M ht0.le fun r hr z => ?_
    obtain ⟨i, e⟩ := z
    have := hk.2 (-t+r) i e
    rw [add_zero, show -t + r + (a+t) = a + r by ring] at this
    rw [this]
    exact ⟨fun q => ⟨by linarith [hr.2], q⟩, fun q => q.2⟩
  have e2 : {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (Prod.map h h) ⁻¹' A := by
    filter_upwards [hr] with w hw
    exact (hA.2 _ hw).symm
  have e : (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =
      (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} := by
    rw [measureReal_congr e1, measureReal_congr e2, measureReal_def, measureReal_def,
      ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
      Measure.map_apply hf (mp.measurable hA.1)]
    rfl
  rw [e, show 2*(c/2)*((n:ℝ)+1) = c*(n+1) by ring]
  exact canonical_tail lineInput.{u}.1 hm hI (t := ⟨t, ht0.le⟩) ((le_max_right _ _).trans ht) hB z
    (by linarith [n.cast_nonneg (α := ℝ)])

lemma levelBound_pos {C s : ℝ} (hC : 0 < C) (hs : 0 < s) : 0 < levelBound C s := by
  have : 0 < 1 - Real.exp (-s) := by
    have := Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)
    linarith
  unfold levelBound
  positivity

end TetrominoDeposition.Shells.Tilted
