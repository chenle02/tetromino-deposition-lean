/-
Le Chen. The pigeonhole over tubes. The fields whose path scores c₀ and moves at most w₀
inside each of m segments of length k lie, when clean, in one of 9^m measurable sets, each
with a tube that covers the region of the path. So the boost holds for the whole set at the
price of the factor 9^m. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateBoost
public import TetrominoDeposition.Cell.PowerRateRound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

/-- The horizon of m segments of length k. -/
abbrev horizon (k m : ℕ) : Time := ((m * k : ℕ) : Time)

lemma seg_mul {k m : ℕ} (hk : 0 < k) (hm : 0 < m) : seg k (horizon k m) + 1 = m := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : ((horizon k m : Time) : ℝ) / k = (m : ℕ) := by
    simp only [horizon]
    push_cast
    field_simp
  unfold seg
  rw [e, Nat.ceil_natCast]
  omega

variable (d : ℤ) (L : ℕ)

/-- The pairs (site, segment) of the path of a field over m segments. -/
def pairs (k m : ℕ) (g : Profile ℝ) (y : ℤ) (x : ClockField) : List (ℤ × ℕ) :=
  segSites (wordSeg d L (horizon k m) k x) g y (seg k (horizon k m))

/-- The fields whose path scores c₀, stays in the box, and moves at most w₀
inside each segment. -/
def confSet (k m w₀ : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) : Set ClockField :=
  {x | c₀ ≤ (wordAt d L (horizon k m) x).foldr readRow g y ∧
    (∀ i ∈ pathSites (wordAt d L (horizon k m) x) g y, i ∈ Finset.Ico d (d + L)) ∧
    ∀ p ∈ pairs d L k m g y x, ∀ p' ∈ pairs d L k m g y x, p.2 = p'.2 → |p.1 - p'.1| ≤ w₀}

/-- The fields whose path scores c₀, stays in the box, and stays within w of
the site s j in each segment j. -/
def tubeSet (k m w : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) (s : ℕ → ℤ) : Set ClockField :=
  {x | c₀ ≤ (wordAt d L (horizon k m) x).foldr readRow g y ∧
    (∀ i ∈ pathSites (wordAt d L (horizon k m) x) g y, i ∈ Finset.Ico d (d + L)) ∧
    ∀ p ∈ pairs d L k m g y x, p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)}

lemma tubeSet_meas (k m w : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) (s : ℕ → ℤ) :
    MeasurableSet (tubeSet d L k m w g y c₀ s) := by
  have e : tubeSet d L k m w g y c₀ s = wordSeg d L (horizon k m) k ⁻¹'
      {W | c₀ ≤ (W.map Prod.fst).foldr readRow g y ∧
        (∀ i ∈ pathSites (W.map Prod.fst) g y, i ∈ Finset.Ico d (d + L)) ∧
        ∀ p ∈ segSites W g y (seg k (horizon k m)), p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)} := by
    ext x
    constructor <;> intro hx <;>
      simpa only [tubeSet, pairs, Set.mem_ofPred_eq, Set.mem_preimage, wordSeg_fst] using hx
  rw [e]
  exact wordSeg_meas d L (horizon k m) k MeasurableSpace.measurableSet_top

/-- A clean field of the first set lies in one of the coded tube sets. -/
lemma conf_sub {x : ClockField} (hx : Clean x) {k m w₀ : ℕ} (hw : 1 ≤ w₀) {g : Profile ℝ}
    {y : ℤ} {c₀ : ℝ} (hx' : x ∈ confSet d L k m w₀ g y c₀) :
    ∃ f : Fin (seg k (horizon k m) + 1) → Fin 9,
      x ∈ tubeSet d L k m (2 * w₀) g y c₀ (decode y w₀ f) := by
  have gx := keys_timed d L hx (horizon k m)
  have sorted : (wordSeg d L (horizon k m) k x).Pairwise fun a b => b.2 ≤ a.2 :=
    List.pairwise_map.mpr (gx.1.imp fun h => seg_mono k h.le)
  have hJ : ∀ a ∈ wordSeg d L (horizon k m) k x, a.2 ≤ seg k (horizon k m) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact seg_mono k ((gx.2 q).mp hq).2.1.2
  obtain ⟨f, hf⟩ := round_exists hw y (segSites_top g y hJ) (segSites_cov sorted g y)
    (segSites_adj g y) hx'.2.2 (segSites_le sorted g y hJ)
  exact ⟨f, hx'.1, hx'.2.1, hf⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}

/-- The boost for the confined fields: launches added in the best of the 9^m
tubes raise the score by lam T/2. -/
theorem tube_boost (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {k m w₀ : ℕ} (hk : 0 < k) (hm : 0 < m) (hw : 1 ≤ w₀) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) :
    (P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 ≤
      (9 ^ m) ^ 2 * (P {ω | fieldOf (N ω) (B ω) ∈
          scoreSet d L (horizon k m) g y (c₀ + lam * horizon k m / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 *
          (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * k))))) := by
  let A : (Fin (seg k (horizon k m) + 1) → Fin 9) → Set Ω := fun f =>
    {ω | clocksOf N B ω ∈ tubeSet d L k m (2 * w₀) g y c₀ (decode y w₀ f)}
  have each : ∀ f, (P (A f) *
      (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 ≤
      P {ω | fieldOf (N ω) (B ω) ∈
          scoreSet d L (horizon k m) g y (c₀ + lam * horizon k m / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 *
          (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * k)))) := by
    intro f
    have key := boost_sq d L h h' lam (horizon k m)
      (tubeOf_proper k m (2 * w₀) (decode y w₀ f)) g y c₀
      (tubeSet_meas d L k m (2 * w₀) g y c₀ (decode y w₀ f))
      (fun x hx cx => ⟨hx.1, hx.2.1, tubeOf_covered d L cx hk _ g y hx.2.2⟩)
    rw [tubeOf_size α hk] at key
    exact key
  have sub : ∀ᵐ ω ∂P, clocksOf N B ω ∈ confSet d L k m w₀ g y c₀ → ω ∈ ⋃ f, A f := by
    filter_upwards [regular_ae h.1] with ω hn hω
    obtain ⟨f, hf⟩ := conf_sub d L (clean_field hn (B ω)) hw hω
    exact Set.mem_iUnion.mpr ⟨f, hf⟩
  have le1 : P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} ≤ ∑ f, P (A f) :=
    (measure_mono_ae (μ := P) (s := {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀})
      (t := ⋃ f, A f) sub).trans (measure_iUnion_fintype_le P A)
  obtain ⟨f₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun f => P (A f))
    Finset.univ_nonempty
  have le2 : ∑ f, P (A f) ≤ 9 ^ m * P (A f₀) := by
    calc ∑ f, P (A f) ≤ ∑ _f : Fin (seg k (horizon k m) + 1) → Fin 9, P (A f₀) :=
          Finset.sum_le_sum fun f hf => hmax f hf
      _ = 9 ^ m * P (A f₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, seg_mul hk hm, nsmul_eq_mul]
        push_cast
        rfl
  calc (P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2
      ≤ (9 ^ m * P (A f₀) *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 := by
        gcongr
        exact le1.trans le2
    _ = (9 ^ m) ^ 2 * (P (A f₀) *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 := by
        rw [mul_assoc, mul_pow]
    _ ≤ _ := by
        gcongr
        exact each f₀

/-- Under the law of the clocks the score of the box is at most the height. -/
lemma score_le_flow (h : MarkedClocks α P N B) (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) :
    P {ω | fieldOf (N ω) (B ω) ∈ scoreSet d L T g y c} ≤
      P {ω | c ≤ flow realStep (N ω) (marks (B ω)) 0 g T y} := by
  have sub : ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ scoreSet d L T g y c →
      c ≤ flow realStep (N ω) (marks (B ω)) 0 g T y := by
    filter_upwards [search_event h.1] with ω hω hs
    have hs' : c ≤ (wordAt d L T (fieldOf (N ω) (B ω))).foldr readRow g y := hs
    rw [wordAt_field d L hω.1.1 (B ω) T] at hs'
    exact hs'.trans ((boxSched_spec d L hω.1.1 0 T).bounded hω.1 (B ω) g y)
  exact measure_mono_ae (μ := P) (s := {ω | fieldOf (N ω) (B ω) ∈ scoreSet d L T g y c})
    (t := {ω | c ≤ flow realStep (N ω) (marks (B ω)) 0 g T y}) sub

end TetrominoDeposition.Cell.Extra
