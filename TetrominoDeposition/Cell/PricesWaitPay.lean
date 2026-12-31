/-
Le Chen. The wait count, last part (2): the price difference pays for an early meeting, less
the time at which the line has a tie with a launch nearby. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PricesWaitLine
public import TetrominoDeposition.Cell.IncrementPricesEarly

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical

/-- Fatou for sets of a finite measure. -/
lemma measure_often {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {E : ℕ → Set X} (hE : ∀ q, MeasurableSet (E q)) {M : ℝ≥0∞}
    (hM : ν {x | ∃ᶠ q : ℕ in atTop, x ∈ E q} < M) : ∀ᶠ q in atTop, ν (E q) < M := by
  let K := fun m : ℕ => ⋃ q ≥ m, E q
  have hK : ∀ m, MeasurableSet (K m) := fun m =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hE q
  have ha : Antitone K := fun m m' h => iUnion_mono fun q =>
    iUnion_subset fun hq => subset_iUnion_of_subset (h.trans hq) subset_rfl
  have hl := tendsto_measure_iInter_atTop (μ := ν) (fun m => (hK m).nullMeasurableSet) ha
    ⟨0,measure_ne_top _ _⟩
  have e : ⋂ m, K m = {x | ∃ᶠ q : ℕ in atTop, x ∈ E q} := by
    ext x
    simp only [K, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, frequently_atTop]
  rw [e] at hl
  filter_upwards [hl.eventually_lt_const hM] with q hq
  exact (measure_mono (subset_iUnion₂_of_subset q le_rfl subset_rfl)).trans_lt hq

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {r t Δ : Time} {y a : ℤ}

/-- E:fixed-wait-cost on the line: the short waits of all large boxes. -/
theorem short_line (h : MarkedClocks α P N B) (hy : 1 ≤ y) (a : ℤ) (Δ r t : Time) {M : ℝ≥0∞}
    (hM : ∫⁻ s in Ioc (r:ℝ) (t:ℝ), P {ω | lineTie (N ω) (B ω) t s.toNNReal y a Δ} < M) :
    ∀ᶠ q : ℕ in atTop, P {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} ≤
      2 * ENNReal.ofReal α * M := by
  let E : ℕ → Set (ℝ × Ω) := fun q => {z | waitTie (Finset.Icc (-q : ℤ) q) y a Δ t
    (fieldOf (N z.2) (B z.2)) z.1.toNNReal}
  have hE : ∀ q, MeasurableSet (E q) := fun q =>
    (((clocks_meas h).comp measurable_snd).prodMk
      (measurable_real_toNNReal.comp measurable_fst)) (waitTie_set _ y a Δ t)
  let ν := (volume.restrict (Ioc (r:ℝ) (t:ℝ))).prod P
  have hT : MeasurableSet {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const (q ≥ m)).inter (hE q)
  have hν : ν {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} < M := by
    refine lt_of_le_of_lt ?_ hM
    rw [Measure.prod_apply hT]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => measure_mono_ae ?_
    filter_upwards [(depth_and_good h.1).2] with ω hω hf
    exact wait_line hω (Real.toNNReal_le_iff_le_coe.2 hs.2) hy hf
  filter_upwards [measure_often ν hE hν] with q hq
  refine (short_price h hy q a Δ r t).trans (mul_le_mul' le_rfl ?_)
  refine le_trans (le_of_eq ?_) hq.le
  rw [Measure.prod_apply (hE q)]
  rfl

/-- The gain pays for an early meeting at the price a, less the short waits. -/
theorem pay_short (h : MarkedClocks α P N B) (hy : 1 ≤ y) (hr : r ≤ t) (hΔ : Δ ≤ r) (a : ℤ)
    (R : Bits) {M : ℝ}
    (hM : ∀ᶠ q : ℕ in atTop, P.real {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} ≤ M) :
    pairRate α Δ * (P.real {ω | ancestor 0 r t ((N ω,B ω),R) 0 =
        ancestor 0 r t ((N ω,B ω),R) y ∧ diffScore N B t y 0 ω = a} - M) ≤
      hinge P N B t (y+1) 0 a - hinge P N B t y 0 a := by
  have hg := (depth_and_good h.1).2
  have h0 : 0 ≤ pairRate α Δ := by
    unfold pairRate; have := α.2.1; positivity
  have hl := (safe_limit h t hy 0 a).add (exit_prob h t y 0)
  rw [add_zero] at hl
  let S := fun q => P.real {ω | boxRows N B q ω ∈ shortSet q y a Δ r t}
  have hm : Tendsto (fun q => pairRate α Δ * max (S q) M) atTop (𝓝 (pairRate α Δ * M)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hM] with q hq
    rw [max_eq_right hq]
  have key := payment_limit (P := P) (E := fun q => {ω | boxRows N B q ω ∈ turnSet q y a r t})
    h0 (hl.add hm) (A := {ω | ancestor 0 r t ((N ω,B ω),R) 0 =
        ancestor 0 r t ((N ω,B ω),R) y ∧ diffScore N B t y 0 ω = a}) ?_ fun q => ?_
  · rw [mul_sub]; linarith
  · filter_upwards [hg] with ω hω hF
    filter_upwards [turn_in_boxes hω hy hr hF.1 hF.2] with q hq
    obtain ⟨p,hp⟩ := hq
    exact ⟨p,(hp.congr (fun i hi => (fill_count hi).symm) fun k hk => (fill_mark hk).symm).1⟩
  · have g := pay_box (S := turnTime q y a r t) h t hy a q (waitSet_meas q y a Δ r t)
      (turnTime_meas hy q a r t) (fun x hx => hΔ.trans (turnTime_late hy hx.1).le)
      (by filter_upwards [hg] with ω hω hx hp
          exact gain_of_wait hω.1 hy hx hp)
    have g' : P.real {ω | boxRows N B q ω ∈ turnSet q y a r t} ≤
        P.real {ω | boxRows N B q ω ∈ waitSet q y a Δ r t} + S q := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hs : boxRows N B q ω ∈ shortSet q y a Δ r t
      · exact Or.inr hs
      · exact Or.inl ⟨hω,hs⟩
    calc _ ≤ pairRate α Δ * (P.real {ω | boxRows N B q ω ∈ waitSet q y a Δ r t} + S q) := by gcongr
      _ = pairRate α Δ * P.real {ω | boxRows N B q ω ∈ waitSet q y a Δ r t} +
          pairRate α Δ * S q := mul_add _ _ _
      _ ≤ _ := add_le_add g (by gcongr; exact le_max_left _ _)

end Competition

end TetrominoDeposition.Cell
