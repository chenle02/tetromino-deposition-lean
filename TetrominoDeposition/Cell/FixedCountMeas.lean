/-
Le Chen. Measurability of the single-source count. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountDepth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

open Competition

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {n : Counts} {s t : Time} {y : ℤ} {h : ℝ}

/-- A finite word suffices to recover the single-source board. -/
lemma search_eventually (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) :
    ∀ᶠ q : ℕ in atTop,
      search y 0 (keepOrdinary (boxWord (-q : ℤ) (2*q+2) n B s t)) =
        right n (marks B) t s y := by
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.mp (eventual_search hn hst y)
  filter_upwards [contains_eventually Λ] with q hq
  obtain ⟨J, hJ, hK⟩ := ordinary_box (-q : ℤ) (2*q+2) hn.1 B s t
  have eq : lineBoard n (marks B) s t y 0 = right n (marks B) t s y := by
    funext i
    simp [lineBoard, right]
  rw [hK, ← eq]
  exact board_unique fun f => ⟨_, hΛ _ hq J hJ B f 0, lineBoard_value hn hst _ _ _ f⟩

lemma single_worth (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) :
    worth (right n b t s y) (rest n b s) = rest n b t y := by
  have g := lineBoard_value hn hst b y 0 (rest n b s)
  have eq : lineBoard n b s t y 0 = right n b t s y := by
    funext i
    simp [lineBoard, right]
  rw [eq, ← rest_flow hn, ← flow_comp reads_real hn b Competition.flat (show (0:Time) ≤ s from bot_le) hst,
    rest_flow hn, rest_flow hn, zero_add] at g
  exact worth_eq g

private def size (Z : Board) (f : Profile ℝ) (h : ℝ) : ℕ :=
  {i : ℤ | ((worth Z f - h : ℝ) : Value) ≤ Z i + (f i : Value)}.ncard

private lemma size_congr {Z : Board} {f g : Profile ℝ}
    (he : ∀ i, Z i ≠ ⊥ → f i = g i) (h : ℝ) : size Z f h = size Z g h := by
  unfold size
  rw [worth_congr he]
  congr 1
  ext i
  by_cases hi : Z i = ⊥
  · simp [hi]
  · simp only [mem_ofPred_eq, he i hi]

theorem count_aemeasurable (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (h : ℝ) :
    AEMeasurable (fun w => count (N w) (marks (M w)) t s y h) μ := by
  let F : ℕ → List Launch → List Launch → ℝ≥0∞ := fun q w v =>
    size (search y 0 (keepOrdinary w))
      ((v.map (restore (-q : ℤ) (2*q+2))).foldr readRow Competition.flat) h
  apply (MeasurableEmbedding.natCast (α := ℝ≥0∞)).aemeasurable_comp_iff.mp
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun q : ℕ => words_meas hc (-q : ℤ) (2*q+2) hst (F q)) ?_
  filter_upwards [search_event hc.1] with w hw
  have hf := starts_finite (b := marks (M w)) (y := y) hw.1 hst
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [search_eventually hw.1 hst (M w) y,
    hf.eventually_all.mpr fun i _ => (rest_line hw.1 (M w) s i).2] with q hq he
  simp only [F, Function.comp_apply]
  rw [← raw_word _ _ hw.1.1, hq]
  have eq : ∀ i, right (N w) (marks (M w)) t s y i ≠ ⊥ →
      boxRest q (N w) (M w) s i = rest (N w) (marks (M w)) s i := by
    intro i hi
    exact he i (fun e => hi (by simp [right, e, IncrementSupply.lift]))
  change _ = (size (right (N w) (marks (M w)) t s y) (boxRest q (N w) (M w) s) h : ℝ≥0∞)
  rw [size_congr eq, size, single_worth hw.1 hst]
  rfl

end FixedCount

end TetrominoDeposition.Cell
