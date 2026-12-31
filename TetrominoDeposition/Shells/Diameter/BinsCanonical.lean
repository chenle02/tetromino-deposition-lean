/-
Le Chen. The tail of the excess on the panel from -t to 0, from the penalty of the
forward clocks. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Shells.ReaderTarget
public import TetrominoDeposition.Shells.Diameter.ExcessDef

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Graphical (Counts good Time)

/-- A history on (-t,0) with excess u is one realized reward from time zero,
with output in the bin. The first half X.1 is not read. -/
lemma excess_event (A : PassageAgreement) {n : Counts} (hn : good n) (b : Cell.Bits)
    (h : Cell.RecordZ) {B : ℝ → ℝ} {t : Time} (hB : 0 < B t) {v z u : ℝ}
    (hE : Excess (B t) v (B t ^ 2) (-(t:ℝ)) t z u (h, Cell.storeField (Cell.fieldOf n b))) :
    ∃ r : Time, r ≤ t ∧ ∃ x y q : ℤ, |(y:ℝ) - z| ≤ B t ^ 2 ∧
      q ∈ Cell.weightsAt n (Cell.marks b) r t x y ∧
      u * B t < (q:ℝ) - ((t:ℝ) - r) * v + |(x:ℝ) - y| / (2 * B t) := by
  obtain ⟨p, hp, hz, hu⟩ := hE
  have hd : p.duration = t := panel_duration hp
  have hp' : p.Across (h, Cell.storeField (Cell.fieldOf n b)) none
      (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := by
    simpa only [panel, neg_add_cancel, NNReal.coe_zero, neg_zero] using hp
  have hw : (p.word, p.finish, p.reward) ∈ Graphical.routes n (Cell.marks b) 0 t p.start := by
    rw [← (A n hn b h 0 t zero_le p.start).1]
    exact ⟨p, hp', rfl, rfl⟩
  refine ⟨0, zero_le, p.finish, p.start, p.reward, ?_, ⟨p.word, hw⟩, ?_⟩
  · rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  · have h1 := mul_lt_mul_of_pos_right hu hB
    have h2 : (|(p.displacement:ℝ)| / (2 * B t ^ 2) - p.cost v / B t) * B t =
        |(p.displacement:ℝ)| / (2 * B t) - p.cost v := by
      field_simp
    rw [h2, History.cost, hd, History.displacement, Int.cast_sub] at h1
    rw [NNReal.coe_zero, sub_zero]
    linarith

universe u

theorem canonical_tail (A : PassageAgreement) {α : unitInterval} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M) {B : ℝ → ℝ} {v t₀ C c : ℝ}
    (hI : Cell.IntervalPenalty P N M v B t₀ C c) {t : Time} (ht : t₀ ≤ (t:ℝ)) (hB : 0 < B t)
    (z : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (P.prod P).real {w | Excess (B t) v (B t ^ 2) (-(t:ℝ)) t z u
      (Prod.map (Cell.stored N M) (Cell.stored N M) w)} ≤ C * Real.exp (-(c*u)) := by
  refine le_trans ?_ (hI t ht z u hu)
  have hg : ∀ᵐ w ∂P.prod P, good (N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae ((Cell.search_event hm.1).mono fun _ h => h.1)
  have hs : (P.prod P).real (univ ×ˢ Cell.intervalEvent N M v B t z u) =
      P.real (Cell.intervalEvent N M v B t z u) := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  rw [← hs]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg] with w hw hE
  exact ⟨mem_univ _, excess_event A hw (M w.2) (Cell.stored N M w.1) hB hE⟩

end TetrominoDeposition.Shells.Diameter
