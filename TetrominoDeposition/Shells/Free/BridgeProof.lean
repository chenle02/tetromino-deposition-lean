/-
Le Chen. A common increasing connection event of probability at least one half. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeRead
public import TetrominoDeposition.Shells.Free.BridgeInsert
public import TetrominoDeposition.Shells.Free.BridgeEnds
public import TetrominoDeposition.Shells.Interior.ExitOne

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (Costs CostComparison)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

private lemma bridge_probability (hf : MeasurePreserving f P μ) {E : Set AxisZ}
    (he : MeasurableSet E) {A B : Set Ω} (ha : P.real A ≤ 1/4) (hb : P.real B ≤ 1/4)
    (h : ∀ᵐ ω ∂P, ω ∉ A → ω ∉ B → f ω ∈ E) :
    1/2 ≤ μ.real E := by
  have hu : P.real (f ⁻¹' E)ᶜ ≤ P.real (A ∪ B) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with ω hw he'
    exact or_iff_not_imp_left.mpr fun hA => Classical.byContradiction fun hB => he' (hw hA hB)
  rw [probReal_compl_eq_one_sub (hf.measurable he)] at hu
  rw [measureReal_def,← hf.measure_preimage he.nullMeasurableSet]
  change 1/2 ≤ P.real (f ⁻¹' E)
  linarith only [hu,measureReal_union_le (μ := P) A B,ha,hb]

lemma connectors (hf : MeasurePreserving f P μ) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (h : S.Physical v)
    (hcost : Costs P f S v) : Connectors μ S (v 0) := by
  obtain ⟨B₀,_,h₁⟩ := hcost
  obtain ⟨F,C,k,hF,hC,_,h₂⟩ := h₁ (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := Interior.exit_tail hC (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨bridgeSize F C u k,bridge_size_pos hF hC hu,?_⟩
  filter_upwards [bridge_ready h hF C u k] with s hs a z i j
  obtain ⟨E,he⟩ := bridge_read S (v 0) (bridgeSize F C u k) a s z i j
  refine ⟨E,he,bridge_increasing hc he,?_⟩
  have ht : S.t₀ ≤ 3*s := by linarith only [hs.base,h.t₀_ge]
  have ht' (y : ℤ) := (h₂ (3*s) ht (a-s) y u hu).trans hu'
  refine bridge_probability hf he.1 (ht' (anchor S s z i)) (ht' (anchor S s z j)) ?_
  filter_upwards [hr] with ω hω hi hj
  exact (he.2 _ hω).mpr (bridge_ends h hF hC hu hs (not_not.mp hi) (not_not.mp hj))

end TetrominoDeposition.Shells.Free
