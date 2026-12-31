/-
Le Chen. The guard of one radius fails rarely, uniformly in the radius and at every pair
of cuts, once the larger radii are b steps away and b is large. Book, Chapter 16; the single
shell bound of P:tt-shells.
-/
module

public import TetrominoDeposition.Exchange.Radii.Guard
public import TetrominoDeposition.Exchange.Radii.Setup

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Readers Band LocalTests test span)
open Cell (AxisZ Copies)
open Graphical (Counts)

/-- The single shell bound, summed over the four strips. -/
theorem strips_rare {M : Measure Copies} [IsProbabilityMeasure M] {U : Readers} {σ : ℝ}
    (hR : Variables.Rare M U σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ D, 1 ≤ D → ∀ Z, 1 ≤ Z → ∀ (l : ℕ) (J : Set ℕ),
      (∀ j ∈ J, l + b ≤ j) → M.real (strips U σ Z D l J)ᶜ ≤ ε := by
  filter_upwards [hR (ε/4) (by positivity)] with b hb D hD Z hZ l J hJ
  let F (I : Band) : Set Copies :=
    {z | ∃ j, Variables.radius b * span I ≤ Variables.radius j ∧ z ∉ test U σ Z D I j}
  have hs : (strips U σ Z D l J)ᶜ ⊆
      (F (true,l) ∪ F (false,l)) ∪ (F (true,l+1) ∪ F (false,l+1)) := by
    intro z hz
    simp only [strips, mem_compl_iff, mem_ofPred_eq, not_forall] at hz
    obtain ⟨j, hj, I, hI, hn⟩ := hz
    have hF : z ∈ F I := by
      refine ⟨j, ?_, hn⟩
      simp only [span, Variables.radius, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have := hJ j hj
      unfold Variables.level
      omega
    obtain ⟨e, k⟩ := I
    rcases hI with h | h <;> obtain rfl : k = _ := h <;> cases e
    · exact .inl (.inr hF)
    · exact .inl (.inl hF)
    · exact .inr (.inr hF)
    · exact .inr (.inl hF)
  have h (I : Band) : M.real (F I) ≤ ε/4 := hb D hD Z hZ I
  calc _ ≤ _ := measureReal_mono hs
    _ ≤ (M.real (F (true,l)) + M.real (F (false,l))) +
        (M.real (F (true,l+1)) + M.real (F (false,l+1))) :=
      (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ ≤ ε := by linarith [h (true,l), h (false,l), h (true,l+1), h (false,l+1)]

/-- At every pair of cuts the view has the law of the shell estimates. -/
theorem cut_reads {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads α μ N B)
    {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (A : ℝ) (o : Cut × Cut) :
    MeasurePreserving (fun X : Clock × Clock => view C A (o,X)) (μ.prod μ)
      (shellLaw μ (Cell.stored N B)) := by
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have h (a : ℝ) (d : ℤ) : MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val) := by
    rw [R.law]; exact (hl α Clock μ N B R.clocks a d).1
  have hv : MeasurePreserving (Subtype.val : Clock → AxisZ) μ (μ.map Subtype.val) :=
    ⟨measurable_subtypeVal, rfl⟩
  have := (hv.comp (shift_law hC hC' hm (o.1.1-A) o.1.2 (h _ _))).prod
    (hv.comp (shift_law hC hC' hm (o.2.1-A) o.2.2 (h _ _)))
  rwa [R.law] at this

/-- The clause `Shells.rare` for the guard at one radius, at every pair of cuts. -/
theorem guard_rare {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads α μ N B)
    {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {b₀ : ℝ → ℝ} {U : Readers}
    (hU : LocalTests b₀ (shellLaw μ (Cell.stored N B)) U) {σ : ℝ}
    (hR : Variables.Rare (shellLaw μ (Cell.stored N B)) U σ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ D, 1 ≤ D → ∀ Z, 1 ≤ Z → ∀ (l : ℕ) (J : Set ℕ),
      (∀ j ∈ J, l + b ≤ j) → ∀ (A : ℝ) (o : Cut × Cut),
        (1 + ENNReal.ofReal K) *
          (μ.prod μ) (Prod.mk o ⁻¹' (view C A ⁻¹' strips U σ Z D l J)ᶜ) ≤ ENNReal.ofReal ε := by
  have hP : IsProbabilityMeasure (shellLaw μ (Cell.stored N B)) :=
    ⟨by rw [← (cut_reads R hC hm 0 ((0,0),(0,0))).measure_preimage
      MeasurableSet.univ.nullMeasurableSet, preimage_univ, measure_univ]⟩
  have hk : 0 < 1 + max K 0 := by positivity
  filter_upwards [strips_rare hR (div_pos hε hk)] with b hb D hD Z hZ l J hJ A o
  have h1 : (μ.prod μ) (Prod.mk o ⁻¹' (view C A ⁻¹' strips U σ Z D l J)ᶜ) =
      shellLaw μ (Cell.stored N B) (strips U σ Z D l J)ᶜ :=
    (cut_reads R hC hm A o).measure_preimage (strips_meas hU hD).compl.nullMeasurableSet
  have h2 : (1:ENNReal) + ENNReal.ofReal K = ENNReal.ofReal (1 + max K 0) := by
    rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one,
      ENNReal.ofReal_max]
    simp
  rw [h1, h2, ← ofReal_measureReal, ← ENNReal.ofReal_mul hk.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (1 + max K 0) * (ε / (1 + max K 0)) :=
        mul_le_mul_of_nonneg_left (hb D hD Z hZ l J hJ) hk.le
    _ = ε := mul_div_cancel₀ _ hk.ne'

end TetrominoDeposition.Exchange.Radii
