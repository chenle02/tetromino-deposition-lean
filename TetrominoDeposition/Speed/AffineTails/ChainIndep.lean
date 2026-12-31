/-
Le Chen. Unit (iii) AffineTails: a measurable score-field reader (`read` from
`scoreLaws`) and window scores written through it, so every stop and chain event
is a measurable set. Past windows ending at most at `a` and future windows
starting at or after `a` lie in σ-algebras of `earlierScores a` and `laterScores a`
that are independent by `MarkedRestart`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.CutPassage
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.FutureRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {α : unitInterval}

/-- Score field obtained from a measurable reader on `(n, b)`. -/
def readField (read : Counts × Marks → ScoreField) (N : S → Counts) (B : S → Bits)
    (ω : S) : ScoreField := read (N ω, marks (B ω))

/-- Window score at offset `θ` written through the reader `read` (equals
`winAffineScore` on `good ∧ exactDepth`). -/
def wScoreR (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S) : ℝ :=
  (readField read N B ω y w .output (u + θ)).1 -
    ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)

/-- Left σ-algebra at cut `a`: scores on windows ending at or before `a`. -/
abbrev pastScoreMs (read : Counts × Marks → ScoreField) (a : Time) : MeasurableSpace S :=
  MeasurableSpace.comap (fun ω => earlierScores a (readField read N B ω)) inferInstance

/-- Right σ-algebra at cut `a`: scores on windows starting at or after `a`. -/
abbrev futScoreMs (read : Counts × Marks → ScoreField) (a : Time) : MeasurableSpace S :=
  MeasurableSpace.comap (fun ω => laterScores a (readField read N B ω)) inferInstance

lemma sfield_meas {read : Counts × Marks → ScoreField} (hread : Measurable read)
    (hM : MarkedClocks α P N B) : Measurable (readField read N B) := by
  have hN : Measurable N := (cell_inputs hM).1.1
  have hMB : Measurable (marks ∘ B) := (cell_inputs hM).2.1
  exact hread.comp (hN.prodMk hMB)

lemma wScoreR_eq_winAffineScore {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S)
    (hn : good (N ω)) (he : exactDepth (N ω)) :
    wScoreR P N B read u ν θ y w ω = winAffineScore P N B u ν θ y w ω := by
  unfold wScoreR readField
  rw [hread_eq _ hn he]
  rfl

lemma wScoreR_meas {read : Counts × Marks → ScoreField} (hread : Measurable read)
    (hM : MarkedClocks α P N B) (u ν θ : ℝ) (y : ℤ) (w : Window) :
    Measurable (wScoreR P N B read u ν θ y w) := by
  have hs : Measurable (readField read N B) := sfield_meas hread hM
  have hg : Measurable (fun f : ScoreField => (f y w .output (u + θ)).1 -
      ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)) := by
    fun_prop
  exact hg.comp hs

lemma wScoreR_lt_left {read : Counts × Marks → ScoreField}
    (u ν θ : ℝ) (y : ℤ) (w : Window) {a : Time} (hwa : w.val.2 ≤ a) (R : ℝ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a] {ω | wScoreR P N B read u ν θ y w ω < R} := by
  let g : History a → ℝ := fun h => (h y ⟨w, hwa⟩ .output (u + θ)).1 -
    ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  refine (MeasurableSpace.measurableSet_comap).mpr ⟨g ⁻¹' Iio R, measurableSet_Iio.preimage hg, ?_⟩
  ext ω
  exact Iff.rfl

lemma wScoreR_lt_right {read : Counts × Marks → ScoreField}
    (u ν θ : ℝ) (y : ℤ) {w : Window} {a : Time} (haw : a ≤ w.val.1) (R : ℝ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω | wScoreR P N B read u ν θ y w ω < R} := by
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
  refine (MeasurableSpace.measurableSet_comap).mpr ⟨g ⁻¹' Iio R, measurableSet_Iio.preimage hg, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_preimage, wScoreR, g, laterScores, hmw]

/-- Any `pastScoreMs c` set is also `pastScoreMs t`-measurable when `c ≤ t`. -/
lemma pastScoreMs_mono {read : Counts × Marks → ScoreField} {c t : Time} (hct : c ≤ t) :
    ∀ {A : Set S}, MeasurableSet[pastScoreMs (N := N) (B := B) read c] A →
      MeasurableSet[pastScoreMs (N := N) (B := B) read t] A := by
  intro A hA
  let g : History t → History c :=
    fun h z w side v => h z ⟨w.val, le_trans w.property hct⟩ side v
  have hg : Measurable g := by
    dsimp only [g]
    apply Measurable.of_eval
    intro z
    apply Measurable.of_eval
    intro w
    apply Measurable.of_eval
    intro side
    apply Measurable.of_eval
    intro v
    fun_prop
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨s, hs, hpre⟩
  refine (MeasurableSpace.measurableSet_comap).mpr ⟨g ⁻¹' s, hs.preimage hg, ?_⟩
  rw [← hpre]
  ext ω
  exact Iff.rfl

lemma earlier_later_indep {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (a : Time) :
    IndepFun (fun ω => earlierScores a (readField read N B ω))
      (fun ω => laterScores a (readField read N B ω)) P := by
  have hmr := markedRestart.{v}
  unfold MarkedRestart at hmr
  have hif := (hmr.2 (cellLaw α) S P N (marks ∘ B) (cell_inputs hM) a).1
  dsimp only at hif
  have hc := hif.comp measurable_snd measurable_snd
  have hae : readField read N B =ᵐ[P] fun ω => scores (N ω) (marks (B ω)) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hread_eq (N ω) hω.1 hω.2 (marks (B ω))
  refine hc.congr ?_ ?_
  · filter_upwards [hae] with ω hω
    exact congrArg (earlierScores a) hω.symm
  · filter_upwards [hae] with ω hω
    exact congrArg (laterScores a) hω.symm

/-- Product measure rule for a right event `A` (`futScoreMs a`) and a left event
`B` (`pastScoreMs a`), in the order `A ∩ B` used by `chainSet`. -/
lemma fut_left_real_mul {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (a : Time) {A C : Set S}
    (hA : MeasurableSet[futScoreMs (N := N) (B := B) read a] A)
    (hC : MeasurableSet[pastScoreMs (N := N) (B := B) read a] C) :
    P.real (A ∩ C) = P.real A * P.real C := by
  have hind := (earlier_later_indep hread_eq hM a).symm
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨t, ht, hpreA⟩
  rcases (MeasurableSpace.measurableSet_comap).mp hC with ⟨s, hs, hpreC⟩
  rw [← hpreA, ← hpreC] at *
  have hEN := hind.measure_inter_preimage_eq_mul t s ht hs
  simp only [measureReal_def, hEN, ENNReal.toReal_mul]

end AffineTails
end TetrominoDeposition.Speed
