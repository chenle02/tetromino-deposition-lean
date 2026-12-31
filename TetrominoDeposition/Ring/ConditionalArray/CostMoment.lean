/-
Le Chen. Moments of the passage maximum and diagonal deficit. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Projection
public import TetrominoDeposition.Ring.ConditionalArray.WholeTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

attribute [local instance] Lift.wordSpace Lift.wordSingleton

omit [IsProbabilityMeasure P] in
lemma cost_read {W : Ω → List (Letter L)} (hw : Measurable W) (m : ℝ) :
    Measurable (fun ω => cost (W ω) m) :=
  (measurable_of_countable (fun w : List (Letter L) => cost w m)).comp hw

omit [IsProbabilityMeasure P] in
lemma range_read {W : Ω → List (Letter L)} (hw : Measurable W) :
    Measurable (fun ω => flatRange (W ω)) :=
  (measurable_of_countable (flatRange (L:=L))).comp hw

/-- Take a sufficiently large exponential rate to pay for both
the spatial cover and the desired moment. -/
lemma cost_moment.{u} (ha : 0 < (α:ℝ)) (hr : firstRatios B t₀ a R)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hF : 0 < F) (hc : 0 < c) {q : ℝ} (hq : 1 ≤ q) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        fullPenalty P N M v B t₀ F c →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → joinThree P N M L B v K p →
        ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) → ∀ s t : Time, s ≤ t → (t:ℝ)-s ≤ T →
          let X := fun ω => cost (sliceWord L (N ω) (M ω) s t) (v*((t:ℝ)-s))
          MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ M₀ * B T := by
  let r := max (Real.log 16) (q*Real.log 4+1)
  have hlog : Real.log 16 ≤ r := le_max_left _ _
  have hrate : q*Real.log 4 < r := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨D,G,J,hD,hG,htail⟩ := whole_tail.{u} ha hr hK hp hF hc hlog
  obtain ⟨C,hC,hbound⟩ := dyadic_moment.{u} hq hG hrate J
  refine ⟨C*(2*D),by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen L _ hL h T hT hA s t hst ht X
  have hb := hr.2.2.2.1 T hT
  rw [mul_assoc C]
  refine hbound P X _ (cost_read (slice_meas L hm s t) _) (by positivity) ?_
  intro j hj
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    (htail Ω P N M hm hpen L hL h T hT hA s t hst ht j hj)
  intro ω high good
  have hle := whole.cost_le good (window_fits hL (N ω) (M ω) s t) (by positivity)
  have hn : 0 ≤ X ω := cost_nonneg _ _
  change 2*D*B T*4^j < |X ω| at high
  rw [abs_of_nonneg hn,mul_assoc 2 D,mul_assoc 2] at high
  exact high.not_ge hle

end TetrominoDeposition.Ring.Passages
