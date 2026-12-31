/-
Le Chen. P:sh-chord A4c. Maximum length of marked lists on the fresh product. Book, Chapters
14 and 20. Adapted from Cell/StripMarkedReader, StripMarkedMean and StripMarkedMaximum.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.ClosingTarget
public import TetrominoDeposition.Cell.StripMaximumClosure
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh.Link.Marked.Grid

open Graphical Cell
open Cell.Chord (stripMark markLength stripLists markedList ramp_pull base periodRatio)

variable {n : ℕ} {A S : ℝ} {D : Fin n → ℤ → Film → ℝ}

lemma mark_meas (hm : ∀ k i, Measurable (D k i)) (k : Fin n) (i : ℤ) :
    MeasurableSet (stripMark D A S k i) :=
  measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hm k i).norm)

lemma length_int {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hm : ∀ k i, Measurable (D k i)) (K d : ℕ) :
    Integrable (fun f => (markLength (stripMark D A S) K d f : ℝ)) ρ := by
  apply StripMaximum.integrable
  intro j _
  apply MeasurableSet.nullMeasurableSet
  let M := stripMark D A S
  have he : markedList M j K d = ⋃ p ∈ stripLists n j K d, ⋂ i, M (p.1 i) (p.2 i) := by
    ext f
    simp only [markedList,mem_ofPred_eq,mem_iUnion,mem_iInter,exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => mark_meas hm _ _

lemma length_eq {Ω : Type} {Y : Fin n → ℤ → Ω → ℝ} {f : Film} {g : Ω}
    (he : ∀ k i, D k i f = Y k i g) (K d : ℕ) :
    markLength (stripMark D A S) K d f = markLength (stripMark Y A S) K d g := by
  unfold markLength
  apply Finset.sup_congr rfl
  intro j _
  have h : f ∈ markedList (stripMark D A S) j K d ↔
      g ∈ markedList (stripMark Y A S) j K d := by
    simp only [markedList,stripMark,mem_ofPred_eq,he]
  by_cases e : f ∈ markedList (stripMark D A S) j K d
  · rw [indicator_of_mem e,indicator_of_mem (h.mp e)]
  · rw [indicator_of_notMem e,indicator_of_notMem (mt h.mpr e)]

lemma average {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {Λ : Measure Ω} [IsProbabilityMeasure Λ] {X : Film × Ω → Film}
    {w Z : Film → ℝ} {b : ℝ} (hx : MeasurePreserving X (ρ.prod Λ) ρ)
    (hw : Measurable w) (hi : ∀ p, w (X p) = w p.1) (hz : Integrable Z ρ)
    (hb : ∀ᵐ f ∂ρ, (∫ g, Z (X (f,g)) ∂Λ) ≤ b) :
    let F := {f | w f = 1}
    Integrable (F.indicator Z) ρ ∧ (∫ f, F.indicator Z f ∂ρ) ≤ ρ.real F * b := by
  intro F
  have hF : MeasurableSet F := measurableSet_eq_fun hw measurable_const
  have h := hz.indicator hF
  refine ⟨h,?_⟩
  have hp := hx.integrable_comp_of_integrable h
  rw [← (ramp_pull hx h.aemeasurable).integral_eq,integral_prod _ hp]
  have hu : Integrable (F.indicator fun _ => b) ρ := (integrable_const _).indicator hF
  refine le_trans (integral_mono_ae hp.integral_prod_left hu ?_) ?_
  · filter_upwards [hb] with f hf
    by_cases e : w f = 1
    · simpa only [comp_apply,Set.indicator,F,mem_ofPred_eq,hi,e,ite_true] using hf
    · simp [Set.indicator,F,hi,e]
  · rw [integral_indicator hF,setIntegral_const,smul_eq_mul]

def budget (n L K : ℕ) (A S : ℝ) : Prop :=
  ∀ (Λ : Measure (Fin n → Film)) [IsProbabilityMeasure Λ]
    (Y : Fin n → ℤ → (Fin n → Film) → ℝ),
    iIndepFun (fun k g i => Y k i g) Λ →
    (∀ k i, Measurable (Y k i) ∧ (∀ᵐ g ∂Λ, |Y k i g| ≤ 4*(A^2*S)) ∧
      (∫ g, Y k i g ^ 2 ∂Λ) ≤ 4*(A^2*S)^2 / (2*(L:ℝ)+1)) →
    (∫ g, (markLength (stripMark Y A S) K ⌊2*(n:ℝ)*A^100⌋₊ g:ℝ) ∂Λ) ≤
      2*n*A^(-(65:ℝ))

lemma budgets : ∀ᶠ H : ℝ in atTop,
    let A := base H
    1 ≤ A ∧ ∀ (n L K : ℕ) (S : ℝ), (n:ℝ) = A^2000 → 0 < S →
      A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ (periodRatio H)^10 → budget n L K A S := by
  filter_upwards [stripMaximum.{0} 2 (by norm_num),eventually_ge_atTop (0:ℝ)] with H h hH A
  have ha : 1 ≤ A := Real.one_le_rpow (by norm_num) hH
  refine ⟨ha,?_⟩
  intro n L K S hn hs hl hk Λ _ Y hi hy
  have hd := Nat.floor_le (show 0 ≤ 2*(n:ℝ)*A^100 by positivity)
  exact (h n L K _ S hn hs hl hk hd _ Λ Y hi hy).2.2.2

lemma section_bound {n L K : ℕ} {A S : ℝ} (hb : budget n L K A S)
    {ρ : Measure Film} {Λ : Measure (Fin n → Film)} [IsProbabilityMeasure Λ]
    {D : Fin n → ℤ → Film → ℝ} {X : Film × (Fin n → Film) → Film}
    {Y : Film → Fin n → ℤ → (Fin n → Film) → ℝ}
    (he : ∀ᵐ p ∂ρ.prod Λ, ∀ k i, D k i (X p) = Y p.1 k i p.2)
    (hi : ∀ f, iIndepFun (fun k g i => Y f k i g) Λ)
    (hy : ∀ᵐ f ∂ρ, ∀ k i, Measurable (Y f k i) ∧ (∀ᵐ g ∂Λ, |Y f k i g| ≤ 4*(A^2*S)) ∧
      (∫ g, Y f k i g ^ 2 ∂Λ) ≤ 4*(A^2*S)^2 / (2*(L:ℝ)+1)) :
    ∀ᵐ f ∂ρ, (∫ g, (markLength (stripMark D A S) K ⌊2*(n:ℝ)*A^100⌋₊ (X (f,g)):ℝ) ∂Λ) ≤
      2*n*A^(-(65:ℝ)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod he,hy] with f hf h
  refine (integral_congr_ae ?_).trans_le (hb Λ (Y f) (hi f) h)
  filter_upwards [hf] with g hg
  exact congrArg Nat.cast (length_eq hg _ _)

end TetrominoDeposition.Sh.Link.Marked.Grid
