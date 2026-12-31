/-
Le Chen. Unit (iii) AffineTails lower tail: clock-field `Reads` statements for
`wScoreR` low events and `innerBad` / `prefBadAll` box events on a physical
window `(a, b]` relative to a physical cut `cut`. Future cut field is
`X.future (α * cut)` and past cut field is `X.past (α * cut)` for
`X = ltDiagram α hα P N B hM`. Independence of past and future records at the
deterministic clock cut `α * cut` comes from `Diagram.clock_cut lineInput.{v}`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTClockReads
public import TetrominoDeposition.Speed.AffineTails.PrefixBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

section WinReads

variable {α : unitInterval} {hα : 0 < (α : ℝ)} {S : Type v} [MeasurableSpace S] {P : Measure S}
  [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}

lemma wCT_lt_reads_future {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν R : ℝ) (y : ℤ) {a b : Time} (hab : a ≤ b)
    {cut : ℝ} (hcut : 0 ≤ cut) (hcut_a : cut ≤ (a : ℝ)) :
    (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).future ((α : ℝ) * cut))
      {ω | wScoreR P N B read u ν 0 y (wCT a b) ω < R} := by
  let X := ltDiagram α hα P N B hM
  have hk : X.KernelInput := kernelInput_of_model X lineInput.{v}
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha' : (0 : ℝ) ≤ (α : ℝ) * (a : ℝ) := mul_nonneg hα.le ha0
  have hp' : (0 : ℝ) ≤ (α : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    mul_nonneg hα.le (sub_nonneg.mpr habR)
  have hcut' : (0 : ℝ) ≤ (α : ℝ) * cut := mul_nonneg hα.le hcut
  have ha_le : (α : ℝ) * cut ≤ (α : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hcut_a hα.le
  have hs : X.Sees (X.future ((α : ℝ) * cut)) ((α : ℝ) * (a : ℝ))
      ((α : ℝ) * ((b : ℝ) - (a : ℝ))) :=
    X.future_sees lineInput.{v} hk hcut' ha_le _
  exact wScoreR_lt_reads hread_eq hM u ν R y hab hk (slab_eq_phys X hα hab) hs ha' hp'

lemma wCT_lt_reads_past {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν R : ℝ) (y : ℤ) {a b : Time} (hab : a ≤ b)
    {cut : ℝ} (_hcut : 0 ≤ cut) (hb_cut : (b : ℝ) ≤ cut) :
    (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).past ((α : ℝ) * cut))
      {ω | wScoreR P N B read u ν 0 y (wCT a b) ω < R} := by
  let X := ltDiagram α hα P N B hM
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha' : (0 : ℝ) ≤ (α : ℝ) * (a : ℝ) := mul_nonneg hα.le ha0
  have hp' : (0 : ℝ) ≤ (α : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    mul_nonneg hα.le (sub_nonneg.mpr habR)
  have hsum : (α : ℝ) * (a : ℝ) + (α : ℝ) * ((b : ℝ) - (a : ℝ)) = (α : ℝ) * (b : ℝ) := by ring
  have ht : (α : ℝ) * (a : ℝ) + (α : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (α : ℝ) * cut := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hb_cut hα.le
  have hs : X.Sees (X.past ((α : ℝ) * cut)) ((α : ℝ) * (a : ℝ))
      ((α : ℝ) * ((b : ℝ) - (a : ℝ))) := X.past_sees lineInput.{v} ha' hp' ht
  exact wScoreR_lt_reads hread_eq hM u ν R y hab (kernelInput_of_model X lineInput.{v})
    (slab_eq_phys X hα hab) hs ha' hp'

lemma innerBad_reads_future (hM : MarkedClocks α P N B)
    (u ν hfrac g D m zz : ℝ) {a b : Time} (hab : a ≤ b)
    {cut : ℝ} (hcut : 0 ≤ cut) (hcut_a : cut ≤ (a : ℝ)) :
    (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).future ((α : ℝ) * cut))
      (innerBad N B u ν hfrac g D m zz a b) := by
  let X := ltDiagram α hα P N B hM
  have hk : X.KernelInput := kernelInput_of_model X lineInput.{v}
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha' : (0 : ℝ) ≤ (α : ℝ) * (a : ℝ) := mul_nonneg hα.le ha0
  have hp' : (0 : ℝ) ≤ (α : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    mul_nonneg hα.le (sub_nonneg.mpr habR)
  have hcut' : (0 : ℝ) ≤ (α : ℝ) * cut := mul_nonneg hα.le hcut
  have ha_le : (α : ℝ) * cut ≤ (α : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hcut_a hα.le
  have hs : X.Sees (X.future ((α : ℝ) * cut)) ((α : ℝ) * (a : ℝ))
      ((α : ℝ) * ((b : ℝ) - (a : ℝ))) := X.future_sees lineInput.{v} hk hcut' ha_le _
  have hslab := slab_eq_phys X hα hab
  have hU : X.Reads (X.future ((α : ℝ) * cut))
      (⋃ x : ℤ, ⋃ y : ℤ, ⋃ q : ℤ,
        {ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ) ∧
          (m ≤ (y : ℝ) ∧ (y : ℝ) ≤ m + D ∧ zz * D < innerW u ν g hfrac a b x y q)}) := by
    apply Diagram.reads_iUnion
    intro x
    apply Diagram.reads_iUnion
    intro y
    apply Diagram.reads_iUnion
    intro q
    exact passage_const_reads (X := X) hab hslab hs hk ha' hp' x y q _
  apply hU.congr
  exact Filter.Eventually.of_forall (fun ω => by
    simp only [innerBad, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, y, q, h1, h2, h3, h4⟩
      exact ⟨x, y, q, h3, h1, h2, h4⟩
    · rintro ⟨x, y, q, h3, h1, h2, h4⟩
      exact ⟨x, y, q, h1, h2, h3, h4⟩)

lemma innerBad_reads_past (hM : MarkedClocks α P N B)
    (u ν hfrac g D m zz : ℝ) {a b : Time} (hab : a ≤ b)
    {cut : ℝ} (_hcut : 0 ≤ cut) (hb_cut : (b : ℝ) ≤ cut) :
    (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).past ((α : ℝ) * cut))
      (innerBad N B u ν hfrac g D m zz a b) := by
  let X := ltDiagram α hα P N B hM
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha' : (0 : ℝ) ≤ (α : ℝ) * (a : ℝ) := mul_nonneg hα.le ha0
  have hp' : (0 : ℝ) ≤ (α : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    mul_nonneg hα.le (sub_nonneg.mpr habR)
  have hsum : (α : ℝ) * (a : ℝ) + (α : ℝ) * ((b : ℝ) - (a : ℝ)) = (α : ℝ) * (b : ℝ) := by ring
  have ht : (α : ℝ) * (a : ℝ) + (α : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (α : ℝ) * cut := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hb_cut hα.le
  have hs : X.Sees (X.past ((α : ℝ) * cut)) ((α : ℝ) * (a : ℝ))
      ((α : ℝ) * ((b : ℝ) - (a : ℝ))) := X.past_sees lineInput.{v} ha' hp' ht
  have hslab := slab_eq_phys X hα hab
  have hU : X.Reads (X.past ((α : ℝ) * cut))
      (⋃ x : ℤ, ⋃ y : ℤ, ⋃ q : ℤ,
        {ω : S | passage (X.N ω) (marks (X.B ω)) a b x y = (↑q : WithBot ℤ) ∧
          (m ≤ (y : ℝ) ∧ (y : ℝ) ≤ m + D ∧ zz * D < innerW u ν g hfrac a b x y q)}) := by
    apply Diagram.reads_iUnion
    intro x
    apply Diagram.reads_iUnion
    intro y
    apply Diagram.reads_iUnion
    intro q
    exact passage_const_reads (X := X) hab hslab hs (kernelInput_of_model X lineInput.{v})
      ha' hp' x y q _
  apply hU.congr
  exact Filter.Eventually.of_forall (fun ω => by
    simp only [innerBad, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, y, q, h1, h2, h3, h4⟩
      exact ⟨x, y, q, h3, h1, h2, h4⟩
    · rintro ⟨x, y, q, h3, h1, h2, h4⟩
      exact ⟨x, y, q, h1, h2, h3, h4⟩)

lemma prefBadAll_reads_past (hM : MarkedClocks α P N B)
    (u ν hfrac g D c₀ A : ℝ) {a b : Time} (hab : a ≤ b)
    {cut : ℝ} (hcut : 0 ≤ cut) (hb_cut : (b : ℝ) ≤ cut) :
    (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).past ((α : ℝ) * cut))
      (prefBadAll N B u ν hfrac g D c₀ A a b) := by
  unfold prefBadAll
  apply Diagram.reads_iUnion
  intro i
  exact innerBad_reads_past hM u ν hfrac g D (c₀ + (i : ℝ) * D) (prefZ A hfrac i) hab hcut hb_cut

end WinReads

end AffineTails
end TetrominoDeposition.Speed
