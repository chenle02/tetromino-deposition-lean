/-
Le Chen. Unit (iii) AffineTails: test sets on the finite max `maxScore` over a box
`boxI L i` and the two slopes `{-h, h}` (for `h > 0`), and the corresponding
first-passage stop sets `fstopM` on candidate cut sets. Set and measurability
lemmas for `chainSet` with labels `i : ℤ`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ProcMax
public import TetrominoDeposition.Speed.AffineTails.OneStop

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

/-- The two test slope offsets `±h`. -/
def slopes2 (h : ℝ) : Finset ℝ := {-h, h}

lemma slopes2_nonempty (h : ℝ) : (slopes2 h).Nonempty := by
  simp [slopes2]

lemma mem_slopes2 {h θ : ℝ} : θ ∈ slopes2 h ↔ θ = -h ∨ θ = h := by
  simp [slopes2]

lemma slopes2_abs_le {h θ : ℝ} (hh : 0 < h) (hθ : θ ∈ slopes2 h) : |θ| ≤ h := by
  rw [mem_slopes2] at hθ
  rcases hθ with hθ | hθ <;> subst hθ
  · rw [abs_neg, abs_of_pos hh]
  · exact abs_of_pos hh |>.le

lemma toNNReal_coe_time (c : Time) : Real.toNNReal (c : ℝ) = c := Real.toNNReal_coe

/-- Window score bound for individual `(y, θ)` from `maxScore` at a `Time` cut `c`. -/
lemma wScoreR_le_maxScore_cut {read : Counts × Marks → ScoreField}
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} {c t : Time} {ω : S} {y : ℤ} {θ : ℝ}
    (hy : y ∈ J) (hθ : θ ∈ Θ) :
    wScoreR P N B read u ν θ y (wCT c t) ω ≤
      maxScore P N B read u ν J Θ t (c : ℝ) ω := by
  have h := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
    (J := J) (Θ := Θ) (t := t) (x := (c : ℝ)) (ω := ω) (y := y) (θ := θ) hy hθ
  rw [toNNReal_coe_time c] at h
  exact h

lemma exists_wScoreR_gt_of_maxScore_gt {read : Counts × Marks → ScoreField}
    (u ν R : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJ : J.Nonempty) (hΘ : Θ.Nonempty)
    {t : Time} {c : Time} {ω : S}
    (hgt : R < maxScore P N B read u ν J Θ t (c : ℝ) ω) :
    ∃ y ∈ J, ∃ θ ∈ Θ, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  have h := wScoreR_lt_of_maxScore_gt (P := P) (N := N) (B := B) (read := read)
    (u := u) (ν := ν) (R := R) (J := J) (Θ := Θ) (t := t) (x := (c : ℝ)) (ω := ω) hJ hΘ hgt
  rw [toNNReal_coe_time c] at h
  exact h

/-- `maxScore` test set on box `boxI L i` and slopes `slopes2 h` for window `(min c t, t]`. -/
def maxTestSet (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ) (i : ℤ) (c t : Time) : Set S :=
  {ω | R < maxScore P N B read u ν (boxI L i) (slopes2 h) t (c : ℝ) ω}

/-- `maxScore` test over all integer outputs (union of box tests over boxes). -/
def maxTestAny (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (c t : Time) : Set S :=
  ⋃ y : ℤ, ⋃ θ ∈ slopes2 h, {ω : S | R < wScoreR P N B read u ν θ y (wCT c t) ω}

def fstopM (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ)
    (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) : Set S :=
  maxTestSet P N B read u ν h R L i c t ∩
    (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestAny P N B read u ν h R c' t)ᶜ

lemma maxTestSet_eq_biUnion {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (i : ℤ) (c t : Time) :
    maxTestSet P N B read u ν h R L i c t =
      ⋃ y ∈ boxI L i, ⋃ θ ∈ slopes2 h, {ω : S | R < wScoreR P N B read u ν θ y (wCT c t) ω} := by
  ext ω
  constructor
  · intro hω
    have hgt : R < maxScore P N B read u ν (boxI L i) (slopes2 h) t (c : ℝ) ω := hω
    obtain ⟨y, hy, θ, hθ, hw⟩ := exists_wScoreR_gt_of_maxScore_gt (P := P) (read := read)
      u ν R (boxI_nonempty hL i) (slopes2_nonempty h) hgt
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨y, hy, θ, hθ, hw⟩
  · intro hω
    simp only [Set.mem_iUnion, exists_prop] at hω
    obtain ⟨y, hy, θ, hθ, hw⟩ := hω
    have hle := wScoreR_le_maxScore_cut (P := P) (N := N) (B := B) (read := read) (c := c) (t := t) u ν hy hθ (ω := ω)
    exact lt_of_lt_of_le hw hle

lemma mem_maxTestAny_iff {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {c t : Time} {ω : S} :
    ω ∈ maxTestAny P N B read u ν h R c t ↔
      ∃ y : ℤ, ∃ θ ∈ slopes2 h, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  simp [maxTestAny]

lemma mem_maxTestSet_iff {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (i : ℤ) (c t : Time) {ω : S} :
    ω ∈ maxTestSet P N B read u ν h R L i c t ↔
      ∃ y ∈ boxI L i, ∃ θ ∈ slopes2 h, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  rw [maxTestSet_eq_biUnion hL]
  simp

lemma maxTestSet_le_any {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (i : ℤ) (c t : Time) :
    maxTestSet P N B read u ν h R L i c t ⊆ maxTestAny P N B read u ν h R c t := by
  intro ω hω
  apply mem_maxTestAny_iff.mpr
  obtain ⟨y, hy, θ, hθ, hw⟩ := (mem_maxTestSet_iff hL i c t).mp hω
  exact ⟨y, θ, hθ, hw⟩

lemma mem_fstopM {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    {Cand : Time → Finset Time} {t c : Time} {i : ℤ} {ω : S} :
    ω ∈ fstopM P N B read u ν h R L Cand t i c ↔
      ω ∈ maxTestSet P N B read u ν h R L i c t ∧
      ∀ c' ∈ Cand t, c < c' → ω ∉ maxTestAny P N B read u ν h R c' t := by
  simp only [fstopM, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
    not_exists]
  tauto

lemma maxTestSet_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) {c t : Time} (hc : c ≤ t) (i : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestSet P N B read u ν h R L i c t) := by
  rw [maxTestSet_eq_biUnion hL]
  apply Finset.measurableSet_biUnion
  intro y hy
  apply Finset.measurableSet_biUnion
  intro θ hθ
  exact wScoreR_gt_right u ν θ y (le_min le_rfl hc) R

lemma maxTestAny_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) {c c' t : Time} (hcc' : c ≤ c') (hc' : c' ≤ t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestAny P N B read u ν h R c' t) := by
  apply MeasurableSet.iUnion
  intro y
  apply Finset.measurableSet_biUnion
  intro θ _
  exact wScoreR_gt_right u ν θ y (le_min hcc' (le_trans hcc' hc')) R

lemma maxTestSet_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) {c t a : Time} (ht : t ≤ a) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (maxTestSet P N B read u ν h R L i c t) := by
  rw [maxTestSet_eq_biUnion hL]
  apply Finset.measurableSet_biUnion
  intro y hy
  apply Finset.measurableSet_biUnion
  intro θ hθ
  apply wScoreR_gt_left u ν θ y (wCT c t) _ R
  rw [wCT_end]
  exact ht

lemma maxTestAny_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) {c' t a : Time} (ht : t ≤ a) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (maxTestAny P N B read u ν h R c' t) := by
  apply MeasurableSet.iUnion
  intro y
  apply Finset.measurableSet_biUnion
  intro θ _
  apply wScoreR_gt_left u ν θ y (wCT c' t) _ R
  rw [wCT_end]
  exact ht

lemma fstopM_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time)
    {t : Time} (hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (fstopM P N B read u ν h R L Cand t i c) := by
  have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestSet P N B read u ν h R L i c t) :=
    maxTestSet_fut_meas u ν h R L hL (hCand c hc) i
  have hU : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestAny P N B read u ν h R c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' hc'
    have hlt : c < c' := (Finset.mem_filter.mp hc').2
    have hct' : c' ≤ t := hCand c' (Finset.mem_of_mem_filter c' hc')
    exact maxTestAny_fut_meas u ν h R hlt.le hct'
  have h2 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestAny P N B read u ν h R c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopM_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time)
    {t : Time} (_hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (_hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (fstopM P N B read u ν h R L Cand t i c) := by
  have h1 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (maxTestSet P N B read u ν h R L i c t) :=
    maxTestSet_past_meas u ν h R L hL (le_refl t) i
  have hU : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestAny P N B read u ν h R c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' _
    exact maxTestAny_past_meas u ν h R (le_refl t)
  have h2 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestAny P N B read u ν h R c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopM_disj {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    (↑(Cand t) : Set Time).PairwiseDisjoint (fstopM P N B read u ν h R L Cand t i) := by
  intro c1 hc1 c2 hc2 hne
  change Disjoint (fstopM P N B read u ν h R L Cand t i c1)
    (fstopM P N B read u ν h R L Cand t i c2)
  apply Set.disjoint_left.mpr
  intro ω hω1 hω2
  have h1 := mem_fstopM.mp hω1
  have h2 := mem_fstopM.mp hω2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot := h1.2 c2 hc2 hlt
    apply hnot
    exact maxTestSet_le_any hL i c2 t h2.1
  · have hnot := h2.2 c1 hc1 hgt
    apply hnot
    exact maxTestSet_le_any hL i c1 t h1.1

lemma maxTestSet_amb_meas {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (i : ℤ) (c t : Time) :
    MeasurableSet (maxTestSet P N B read u ν h R L i c t) := by
  rw [maxTestSet_eq_biUnion hL]
  apply Finset.measurableSet_biUnion
  intro y _
  apply Finset.measurableSet_biUnion
  intro θ _
  exact measurableSet_Ioi.preimage (wScoreR_meas hread hM u ν θ y (wCT c t))

lemma maxTestAny_amb_meas {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (c t : Time) :
    MeasurableSet (maxTestAny P N B read u ν h R c t) := by
  apply MeasurableSet.iUnion
  intro y
  apply Finset.measurableSet_biUnion
  intro θ _
  exact measurableSet_Ioi.preimage (wScoreR_meas hread hM u ν θ y (wCT c t))

lemma fstopM_amb_meas {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) :
    MeasurableSet (fstopM P N B read u ν h R L Cand t i c) := by
  apply MeasurableSet.inter (maxTestSet_amb_meas hread hM u ν h R L hL i c t)
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro c' _
  exact maxTestAny_amb_meas hread hM u ν h R c' t

end AffineTails
end TetrominoDeposition.Speed
