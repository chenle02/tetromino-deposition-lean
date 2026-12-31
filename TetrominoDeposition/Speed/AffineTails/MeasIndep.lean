/-
Le Chen. Unit (iii) AffineTails: measurable helpers for window scores and a
countable-parameter independence bound. For events `F i` in a past σ-algebra with
uniform probability bound, and a parameter `X` and event `A` in an independent
future σ-algebra, `P(A ∩ {ω | ω ∈ F (X ω)}) ≤ P A * pF` (summed over disjoint
fibres of `X`, so no count of `ι` appears).
-/
module

public import TetrominoDeposition.Speed.AffineTails.ChainIndep
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits}

lemma pastScoreMs_le (read : Counts × Marks → ScoreField) (hread : Measurable read)
    (hM : MarkedClocks α P N B) (a : Time) :
    ∀ {A : Set S}, MeasurableSet[pastScoreMs (N := N) (B := B) read a] A → MeasurableSet A := by
  intro A hA
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨s, hs, hpre⟩
  rw [← hpre]
  exact ((earlier_meas a).comp (sfield_meas hread hM)) hs

lemma futScoreMs_le (read : Counts × Marks → ScoreField) (hread : Measurable read)
    (hM : MarkedClocks α P N B) (a : Time) :
    ∀ {A : Set S}, MeasurableSet[futScoreMs (N := N) (B := B) read a] A → MeasurableSet A := by
  intro A hA
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨s, hs, hpre⟩
  rw [← hpre]
  exact ((later_meas a).comp (sfield_meas hread hM)) hs

lemma wScoreR_gt_left {read : Counts × Marks → ScoreField}
    (u ν θ : ℝ) (y : ℤ) (w : Window) {a : Time} (hwa : w.val.2 ≤ a) (R : ℝ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a] {ω | R < wScoreR P N B read u ν θ y w ω} := by
  let g : History a → ℝ := fun h => (h y ⟨w, hwa⟩ .output (u + θ)).1 -
    ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  refine (MeasurableSpace.measurableSet_comap).mpr ⟨g ⁻¹' Ioi R, measurableSet_Ioi.preimage hg, ?_⟩
  ext ω
  exact Iff.rfl

lemma wScoreR_gt_right {read : Counts × Marks → ScoreField}
    (u ν θ : ℝ) (y : ℤ) {w : Window} {a : Time} (haw : a ≤ w.val.1) (R : ℝ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω | R < wScoreR P N B read u ν θ y w ω} := by
  let w₀ : Window := ⟨(w.val.1 - a, w.val.2 - a), tsub_le_tsub_right w.property a⟩
  have hmw : moveWindow a w₀ = w := by
    apply Subtype.ext
    apply Prod.ext
    · exact add_tsub_cancel_of_le haw
    · exact add_tsub_cancel_of_le (le_trans haw w.property)
  let g : ScoreField → ℝ := fun f => (f y w₀ .output (u + θ)).1 -
    ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  refine (MeasurableSpace.measurableSet_comap).mpr ⟨g ⁻¹' Ioi R, measurableSet_Ioi.preimage hg, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_preimage, wScoreR, g, laterScores, hmw]

/-- Countable-fibre independence bound in `ℝ≥0∞` for `futScoreMs` (event `A` and
parameter `X`) against `pastScoreMs` (events `F i`). -/
lemma measure_param_fibres_le {ι : Type*} [Countable ι] {α : unitInterval}
    {read : Counts × Marks → ScoreField} {a : Time}
    (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B)
    (X : S → ι) (hX : ∀ i, MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω | X ω = i})
    (A : Set S) (hA : MeasurableSet[futScoreMs (N := N) (B := B) read a] A)
    (F : ι → Set S) (hF : ∀ i, MeasurableSet[pastScoreMs (N := N) (B := B) read a] (F i))
    (pF : ENNReal) (hFp : ∀ i, P (F i) ≤ pF) :
    P (A ∩ {ω | ω ∈ F (X ω)}) ≤ P A * pF := by
  classical
  have hmulEN {A' C' : Set S}
      (hA' : MeasurableSet[futScoreMs (N := N) (B := B) read a] A')
      (hC' : MeasurableSet[pastScoreMs (N := N) (B := B) read a] C') :
      P (A' ∩ C') = P A' * P C' := by
    rcases (MeasurableSpace.measurableSet_comap).mp hA' with ⟨t, ht, hpreA⟩
    rcases (MeasurableSpace.measurableSet_comap).mp hC' with ⟨s, hs, hpreC⟩
    rw [← hpreA, ← hpreC]
    exact (earlier_later_indep hread_eq hM a).symm.measure_inter_preimage_eq_mul t s ht hs
  set Bs := fun i : ι => (A ∩ {ω | X ω = i}) ∩ F i with hBs_def
  have hBmeas : ∀ i, MeasurableSet (Bs i) := by
    intro i
    have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read a] (A ∩ {ω | X ω = i}) := hA.inter (hX i)
    exact (futScoreMs_le read hread hM a h1).inter (pastScoreMs_le read hread hM a (hF i))
  have hBdisj : Pairwise (Function.onFun Disjoint Bs) := by
    intro i j hij
    change Disjoint (Bs i) (Bs j)
    apply Set.disjoint_left.mpr
    intro ω hωi hωj
    have h1 : X ω = i := hωi.1.2
    have h2 : X ω = j := hωj.1.2
    exact hij (h1.symm.trans h2)
  have hUeq : A ∩ {ω | ω ∈ F (X ω)} = ⋃ i : ι, Bs i := by
    ext ω
    simp only [Bs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hAω, hFω⟩
      exact ⟨X ω, ⟨hAω, rfl⟩, hFω⟩
    · rintro ⟨i, ⟨⟨hAω, hXi⟩, hFω⟩⟩
      exact ⟨hAω, hXi ▸ hFω⟩
  have hpart : (⋃ i : ι, (A ∩ {ω | X ω = i})) = A := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, -⟩
      exact hi
    · intro h
      exact ⟨X ω, h, rfl⟩
  have hpartmeas : ∀ i : ι, MeasurableSet (A ∩ {ω | X ω = i}) := by
    intro i
    have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read a] (A ∩ {ω | X ω = i}) := hA.inter (hX i)
    exact futScoreMs_le read hread hM a h1
  have hpartdisj : Pairwise (Function.onFun Disjoint (fun i : ι => A ∩ {ω | X ω = i})) := by
    intro i j hij
    change Disjoint (A ∩ {ω | X ω = i}) (A ∩ {ω | X ω = j})
    apply Set.disjoint_left.mpr
    intro ω hωi hωj
    exact hij (hωi.2.symm.trans hωj.2)
  have hM1 : P (⋃ i : ι, Bs i) = ∑' i : ι, P (Bs i) :=
    measure_iUnion (μ := P) hBdisj hBmeas
  have hM2 : P (⋃ i : ι, (A ∩ {ω | X ω = i})) = ∑' i : ι, P (A ∩ {ω | X ω = i}) :=
    measure_iUnion (μ := P) hpartdisj hpartmeas
  calc P (A ∩ {ω | ω ∈ F (X ω)})
      = ∑' i : ι, P (Bs i) := by rw [hUeq]; exact hM1
    _ ≤ ∑' i : ι, (P (A ∩ {ω | X ω = i}) * pF) := by
        refine tsum_le_tsum (fun i => ?_)
        have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read a] (A ∩ {ω | X ω = i}) := hA.inter (hX i)
        have hEN := hmulEN h1 (hF i)
        have hset : Bs i = (A ∩ {ω | X ω = i}) ∩ F i := rfl
        rw [hset, hEN]
        exact mul_le_mul_of_nonneg_left (hFp i) (by positivity)
    _ = (∑' i : ι, P (A ∩ {ω | X ω = i})) * pF := ENNReal.tsum_mul_right
    _ = P A * pF := by rw [← hM2, hpart]

/-- Convert `P s ≤ ENNReal.ofReal r` to `P.real s ≤ r` for `0 ≤ r`. -/
lemma real_le_of_measure_ofReal {S' : Type*} [MeasurableSpace S'] (P : Measure S') [IsProbabilityMeasure P]
    {s : Set S'} {r : ℝ} (hr : 0 ≤ r) (h : P s ≤ ENNReal.ofReal r) : P.real s ≤ r := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono (by finiteness) h

end AffineTails
end TetrominoDeposition.Speed
