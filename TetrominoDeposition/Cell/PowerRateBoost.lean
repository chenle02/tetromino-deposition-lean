/-
Le Chen. The boost: if the word of the field scores c₀ along a path whose region a set of
boxes covers, then the field with launches added in the boxes scores c₀ + lam T/2 with at
least the same probability up to the Poisson factor; with the second moment of the density
this bounds the probability of the high score under the old law from below. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

variable (d : ℤ) (L : ℕ)

/-- The fields whose word in the box scores at least c at y from the profile g. -/
def scoreSet (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) : Set ClockField :=
  {x | c ≤ (wordAt d L T x).foldr readRow g y}

lemma scoreSet_meas (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) :
    MeasurableSet (scoreSet d L T g y c) :=
  wordAt_meas d L T (t := {W | c ≤ W.foldr readRow g y}) MeasurableSpace.measurableSet_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}

/-- Adding launches in a region raises the score by lam T/2 with the Poisson
probability, on a measurable set of fields that score c₀ along a path whose
region the boxes cover. -/
theorem boost (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam T : Time)
    {O : Finset Observation} (hO : Proper O) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ)
    {𝒢 : Set ClockField} (h𝒢 : MeasurableSet 𝒢)
    (good : ∀ x ∈ 𝒢, Clean x → c₀ ≤ (wordAt d L T x).foldr readRow g y ∧
      (∀ i ∈ pathSites (wordAt d L T x) g y, i ∈ Finset.Ico d (d + L)) ∧
      Covered O (region d L T x g y)) :
    P {ω | clocksOf N B ω ∈ 𝒢} * (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8)))) ≤
      (P.prod P') {z | fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2)) ∈
        scoreSet d L T g y (c₀ + lam * T / 2)} := by
  set ε := ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8)))
  let G : Set Ω := {ω | clocksOf N B ω ∈ 𝒢}
  have hG : MeasurableSet G := clocks_meas h h𝒢
  have mZ : Measurable (fun z : Ω × Ω' => clocksOf N B z.1 + added lam O (clocksOf N' B' z.2)) :=
    ((clocks_meas h).comp measurable_fst).add
      ((added_meas lam O).comp ((clocks_meas h').comp measurable_snd))
  let U : Set (Ω × Ω') := {z | fieldOf (N z.1) (B z.1) +
    added lam O (fieldOf (N' z.2) (B' z.2)) ∈ scoreSet d L T g y (c₀ + lam * T / 2)}
  have hU : MeasurableSet U := mZ (scoreSet_meas d L T g y (c₀ + lam * T / 2))
  have mer := Measure.ae_ae_of_ae_prod (added_merged h h' lam hO)
  have key : ∀ᵐ ω ∂P, G.indicator (fun _ => 1 - ε) ω ≤ P' (Prod.mk ω ⁻¹' U) := by
    filter_upwards [mer, regular_ae h.1] with ω hm hn
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      have cx : Clean (clocksOf N B ω) := clean_field hn (B ω)
      obtain ⟨c1, hin, cov⟩ := good _ hω cx
      let S : Set Ω' := {ω' | (count (region d L T (clocksOf N B ω) g y)
        (added lam O (clocksOf N' B' ω')) : ℝ) ≤ lam * T / 2}
      have low : P' S ≤ ε := path_count_low d L h' lam cx T g y hO cov
      have big : 1 - ε ≤ P' Sᶜ := by
        have t := measure_univ_le_add_compl (μ := P') S
        rw [measure_univ] at t
        refine tsub_le_iff_left.mpr (t.trans ?_)
        gcongr
      refine big.trans (measure_mono_ae (hm.mono fun ω' hM hS => ?_))
      obtain ⟨-, ca0, cs0, ap0⟩ := hM
      have ca : Clean (added lam O (clocksOf N' B' ω')) := ca0
      have cs : Clean (clocksOf N B ω + added lam O (clocksOf N' B' ω')) := cs0
      have ap : ∀ p q v, leftLim (clocksOf N B ω p) v < clocksOf N B ω p v →
          ¬ leftLim (added lam O (clocksOf N' B' ω') q) v <
            added lam O (clocksOf N' B' ω') q v := ap0
      have xm : ∀ p, Monotone (clocksOf N B ω p) := fun p => (cx.2 p.2 p.1).2.1
      have am : ∀ p, Monotone (added lam O (clocksOf N' B' ω') p) :=
        fun p => (ca.2 p.2 p.1).2.1
      have pg := path_gain d L cx ca cs ap T g y hin
      have fe := fold_extras (marked d L T (clocksOf N B ω)
        (clocksOf N B ω + added lam O (clocksOf N' B' ω'))) g y
      rw [marked_all, marked_kept d L cx cs T fun i e v r => (ring_sum xm am i e v).mpr (Or.inl r)]
        at fe
      have pg' : (count (region d L T (clocksOf N B ω) g y)
          (added lam O (clocksOf N' B' ω')) : ℝ) ≤
          extras (marked d L T (clocksOf N B ω)
            (clocksOf N B ω + added lam O (clocksOf N' B' ω'))) g y := by
        exact_mod_cast pg
      have hS' : (lam : ℝ) * T / 2 < count (region d L T (clocksOf N B ω) g y)
          (added lam O (clocksOf N' B' ω')) := not_le.mp hS
      show c₀ + lam * T / 2 ≤ (wordAt d L T (clocksOf N B ω +
        added lam O (clocksOf N' B' ω'))).foldr readRow g y
      linarith only [pg', hS', c1, fe]
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  calc P G * (1 - ε) = ∫⁻ ω, G.indicator (fun _ => 1 - ε) ω ∂P := by
        rw [lintegral_indicator_const hG, mul_comm]
    _ ≤ ∫⁻ ω, P' (Prod.mk ω ⁻¹' U) ∂P := lintegral_mono_ae key
    _ = (P.prod P') U := (Measure.prod_apply hU).symm

/-- With the second moment of the density: the high score has at least this
probability under the old law. -/
theorem boost_sq (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam T : Time)
    {O : Finset Observation} (hO : Proper O) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ)
    {𝒢 : Set ClockField} (h𝒢 : MeasurableSet 𝒢)
    (good : ∀ x ∈ 𝒢, Clean x → c₀ ≤ (wordAt d L T x).foldr readRow g y ∧
      (∀ i ∈ pathSites (wordAt d L T x) g y, i ∈ Finset.Ico d (d + L)) ∧
      Covered O (region d L T x g y)) :
    (P {ω | clocksOf N B ω ∈ 𝒢} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8))))) ^ 2 ≤
      P {ω | fieldOf (N ω) (B ω) ∈ scoreSet d L T g y (c₀ + lam * T / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) :=
  (pow_le_pow_left (boost d L h h' lam T hO g y c₀ h𝒢 good) 2).trans
    (added_event h h' lam hO (scoreSet_meas d L T g y (c₀ + lam * T / 2)))

end TetrominoDeposition.Cell.Extra
