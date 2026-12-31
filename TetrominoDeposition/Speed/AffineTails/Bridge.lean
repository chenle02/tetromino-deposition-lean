/-
Le Chen. Unit (iii) AffineTails: bridge between `passage` and `lineScore`,
vanishing scores on the empty window, the `s = 0` empty-event facts, and
outer-measure monotonicity under almost-everywhere inclusion.
-/
module

public import TetrominoDeposition.Speed.AffineTails.DSize
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.FirstWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

/-- Outer measure is monotone under a.e. inclusion, with no measurability of `E`. -/
lemma real_le_of_ae_subset {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {E F : Set S} (h : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ F) : P.real E ≤ P.real F := by
  apply ENNReal.toReal_mono (measure_ne_top P F)
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact hω

/-- An almost-everywhere inclusion into a set `F`
bounds the outer-measure probability `P.real E` by `P.real F`. -/
lemma real_le_of_ae_mem {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (E F : Set S)
    (h : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ F) : P.real E ≤ P.real F :=
  real_le_of_ae_subset P h

lemma pay_output_sub (u : ℝ) (i q : ℤ) :
    pay .output u (i, q) = (q : ℝ) + u * (i : ℝ) := by
  simp [pay, EndFixed.start, EndFixed.finish]

lemma mem_choices_output {n : Counts} {b : Marks} {y : ℤ} {w : Window} {x q : ℤ} :
    (x - y, q) ∈ choices n b y w .output ↔
      passage n b w.val.1 w.val.2 x y = (↑q : WithBot ℤ) := by
  simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
  have heq : y + (x - y) = x := by ring
  rw [heq]

lemma pay_mem_lineScore_le {n : Counts} {b : Marks} {y : ℤ} {w : Window}
    (hn : good n) (he : exactDepth n) {u : ℝ} {x q : ℤ}
    (hpass : passage n b w.val.1 w.val.2 x y = (↑q : WithBot ℤ)) :
    (q : ℝ) + u * ((x : ℝ) - y) ≤ lineScore n b y w .output u := by
  have hmem : (x - y, q) ∈ choices n b y w .output := mem_choices_output.mpr hpass
  have hle := (score_is_max (u := u) (b := b) (z := y) (w := w) (side := .output) hn he).2
    (mem_image_of_mem (pay .output u) hmem)
  have hp : pay .output u (x - y, q) = (q : ℝ) + u * ((x : ℝ) - y) := by
    rw [pay_output_sub]
    push_cast
    ring
  rw [hp] at hle
  exact hle

/-- The incoming score over the degenerate window `(0, 0]` is zero on good records. -/
lemma lineScore_window_zero {n : Counts} {b : Marks} {y : ℤ}
    (hn : good n) (_he : exactDepth n) (u : ℝ) :
    lineScore n b y (initialWindow 0) .output u = 0 := by
  have hzero : ∀ v ∈ pay .output u '' choices n b y (initialWindow 0) .output, v = 0 := by
    rintro v ⟨⟨i, q⟩, hmem, rfl⟩
    have hpass : passage n b (0 : Time) (0 : Time) (y + i) y = (↑q : WithBot ℤ) := by
      simpa [choices, EndFixed.start, EndFixed.finish, initialWindow] using hmem
    rw [passage_instant hn] at hpass
    by_cases hxy : y + i = y
    · rw [ite_eq_left hxy] at hpass
      have hq : (0 : ℤ) = q := WithBot.coe_inj.mp hpass
      have hi : i = 0 := by omega
      subst hi
      subst hq
      simp [pay, EndFixed.start, EndFixed.finish]
    · rw [ite_eq_right hxy] at hpass
      exact (WithBot.bot_ne_coe hpass).elim
  have hnonempty : (pay .output u '' choices n b y (initialWindow 0) .output).Nonempty := by
    obtain ⟨q, hq, _⟩ := zero_choice hn b y (initialWindow 0) .output
    exact ⟨_, ⟨(0 : ℤ), q⟩, hq, rfl⟩
  have hBdd : BddAbove (pay .output u '' choices n b y (initialWindow 0) .output) :=
    ⟨0, fun v hv => le_of_eq (hzero v hv)⟩
  unfold lineScore
  apply le_antisymm
  · exact csSup_le hnonempty (fun v hv => le_of_eq (hzero v hv))
  · have hmem : ((0 : ℤ), (0 : ℤ)) ∈ choices n b y (initialWindow 0) .output := by
      simp [choices, EndFixed.start, EndFixed.finish, initialWindow, passage_instant hn]
    have h0mem : (0 : ℝ) ∈ pay .output u '' choices n b y (initialWindow 0) .output := by
      refine ⟨_, hmem, ?_⟩
      simp [pay, EndFixed.start, EndFixed.finish]
    exact le_csSup hBdd h0mem

/-- First event of the target, verbatim shape for `D`, `g`, `m`, `z`. -/
def firstEvent {S : Type*} [MeasurableSpace S] (N : S → Counts) (B : S → Bits)
    (u ν h g D m z : ℝ) (s : Time) : Set S :=
  {ω | ∃ (a : Time) (x y q : ℤ), a ≤ s ∧ m ≤ y ∧ (y : ℝ) ≤ m + D ∧
    passage (N ω) (marks (B ω)) a s x y = (↑q : WithBot ℤ) ∧
    z * D < (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
      h / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)|}

/-- Second event of the target. -/
def secondEvent {S : Type*} [MeasurableSpace S] (P : Measure S) (N : S → Counts) (B : S → Bits)
    (u ν D z : ℝ) (s : Time) : Set S :=
  {ω | affineScore P N B u ν 0 0 s ω < -(z * D)}

/-- Second event is almost surely empty at `s = 0` and has probability at most `C e^{-c z}`. -/
lemma secondEvent_zero_bound {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    (h : MarkedClocks α P N B) (u ν : ℝ) {D z C c : ℝ} (hD : 1 ≤ D) (hz : 1 ≤ z)
    (hC : 0 < C) (s : Time) (hs : s = 0) :
    P.real (secondEvent P N B u ν D z s) ≤ C * Real.exp (-(c * z)) := by
  subst s
  have hae : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω) := search_event (cell_inputs h).1
  have hle : P.real (secondEvent P N B u ν D z 0) ≤ P.real (∅ : Set S) := by
    apply real_le_of_ae_mem
    filter_upwards [hae] with ω hω hmem
    simp only [secondEvent, Set.mem_ofPred_eq] at hmem
    have hsc : scoreFromZero N (marks ∘ B) .output u 0 (0 : Time) ω = 0 := by
      simpa [scoreFromZero] using lineScore_window_zero hω.1 hω.2 u
    have hz0 : affineScore P N B u ν 0 0 (0 : Time) ω = 0 := by
      simp [affineScore, hsc]
    rw [hz0] at hmem
    have hzD : (0 : ℝ) < z * D := mul_pos (by linarith) (by linarith)
    linarith
  rw [measureReal_empty] at hle
  have hpos : 0 ≤ C * Real.exp (-(c * z)) := by positivity
  exact le_trans hle hpos

/-- First event is almost surely empty at `s = 0` and has probability at most `C e^{-c z}`. -/
lemma firstEvent_zero_bound {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    (h : MarkedClocks α P N B) (u ν hfrac g : ℝ) {D m z C c : ℝ}
    (hD : 1 ≤ D) (hz : 1 ≤ z) (hC : 0 < C) (s : Time) (hs : s = 0) :
    P.real (firstEvent N B u ν hfrac g D m z s) ≤ C * Real.exp (-(c * z)) := by
  subst s
  have hae : ∀ᵐ ω ∂P, good (N ω) := (search_event (cell_inputs h).1).mono fun ω hω => hω.1
  have hle : P.real (firstEvent N B u ν hfrac g D m z 0) ≤ P.real (∅ : Set S) := by
    apply real_le_of_ae_mem
    filter_upwards [hae] with ω hω hmem
    simp only [firstEvent, Set.mem_ofPred_eq] at hmem
    obtain ⟨a, x, y, q, ha_le, hy1, hy2, hpass, hlt⟩ := hmem
    have ha0 : a = 0 := le_antisymm ha_le bot_le
    subst a
    rw [passage_instant hω] at hpass
    split_ifs at hpass with hxy
    · have hq : q = 0 := by
        have h0 : (0 : WithBot ℤ) = (↑q : WithBot ℤ) := hpass
        have h00 : (0 : ℤ) = q := WithBot.coe_inj.mp h0
        exact h00.symm
      subst q
      subst x
      push_cast at hlt
      ring_nf at hlt
      have hzD : (0 : ℝ) < z * D := mul_pos (by linarith) (by linarith)
      linarith
    · simp at hpass
  rw [measureReal_empty] at hle
  have hpos : 0 ≤ C * Real.exp (-(c * z)) := by positivity
  exact le_trans hle hpos

end AffineTails
end TetrominoDeposition.Speed
