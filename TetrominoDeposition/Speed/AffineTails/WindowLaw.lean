/-
Le Chen. Unit (iii) AffineTails: scores on a window (a, s] written with the
same centring drift, and their law equality with (0, s - a] via MarkedRestart.
This lets `hn : NearbySlopes` be applied to suffix windows.
-/
module

public import TetrominoDeposition.Speed.AffineTails.Bridge
public import TetrominoDeposition.Cell.RestartClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe v

/-- The inner specification of the `NearbySlopes` for a fixed constant `C_N`. Unfolds
definitionally to the body of `NearbySlopes` after its `∃ C`. -/
def NearbySpec (C_N : ℝ) : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      ∀ u ν h : ℝ, 0 < h →
        (∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) =
          velocity P N (marks ∘ B) u + ν * θ) →
        ∀ T : ℝ, 1 ≤ T → ∀ s : Time, (s : ℝ) ≤ T → ∀ θ : ℝ, |θ| ≤ h → ∀ y : ℤ,
          Integrable (affineScore P N B u ν θ y s) P ∧
          ∫ ω, |affineScore P N B u ν θ y s ω| ∂P ≤
            C_N * horizonScale (affineMean P N B u) T

lemma nearbySpec_of_hn (hn : NearbySlopes.{v}) :
    ∃ C_N : ℝ, 0 < C_N ∧ NearbySpec.{v} C_N := by
  obtain ⟨C_N, hC_N, hspec⟩ := hn
  exact ⟨C_N, hC_N, hspec⟩

/-- Centred score on an arbitrary window `w` at slope `u + θ`. -/
def winAffineScore {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S) : ℝ :=
  lineScore (N ω) (marks (B ω)) y w .output (u + θ) -
    ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)

lemma winAffineScore_initialWindow {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u ν θ : ℝ) (y : ℤ) (s : Time) (ω : S) :
    winAffineScore P N B u ν θ y (initialWindow s) ω = affineScore P N B u ν θ y s ω := by
  simp [winAffineScore, affineScore, scoreFromZero, initialWindow]

lemma winAffineScore_aemeasurable {α : unitInterval} {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    (h : MarkedClocks α P N B) (u ν θ : ℝ) (y : ℤ) (w : Window) :
    AEMeasurable (fun ω => winAffineScore P N B u ν θ y w ω) P := by
  have hm := lineScore_ae (cell_inputs h) y w .output (u + θ)
  exact hm.sub_const _

/-- Window score law invariance by time translation through `a` (`markedRestart`). -/
lemma winAffineScore_moveWindow_identDistrib {α : unitInterval}
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B)
    (u ν θ : ℝ) (y : ℤ) (a : Time) (w : Window) :
    IdentDistrib (fun ω => winAffineScore P N B u ν θ y (moveWindow a w) ω)
      (fun ω => winAffineScore P N B u ν θ y w ω) P P := by
  have hmr := markedRestart
  unfold MarkedRestart at hmr
  have hid := (hmr.2 (cellLaw α) S P N (marks ∘ B) (cell_inputs h) a).2
  dsimp only at hid
  have hls : Measurable (fun p : (Counts × Marks) × ScoreField =>
      (p.2 y w .output (u + θ)).1 - ((w.val.2 : ℝ) - (w.val.1 : ℝ)) *
        (velocity P N (marks ∘ B) u + ν * θ)) := by
    apply Measurable.sub _ measurable_const
    exact measurable_id.snd.eval.eval.eval.eval.fst
  have hcomp := hid.comp hls
  simp only [Function.comp_def, laterScores, scores] at hcomp
  have heqL : (fun ω => lineScore (N ω) (marks (B ω)) y (moveWindow a w) .output (u + θ) -
      ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)) =
      fun ω => winAffineScore P N B u ν θ y (moveWindow a w) ω := by
    funext ω
    simp only [winAffineScore, moveWindow, NNReal.coe_add]
    ring
  have heqR : (fun ω => lineScore (N ω) (marks (B ω)) y w .output (u + θ) -
      ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)) =
      fun ω => winAffineScore P N B u ν θ y w ω := rfl
  exact heqL ▸ heqR ▸ hcomp

lemma winAffineScore_window_identDistrib {α : unitInterval}
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B)
    (u ν θ : ℝ) (y : ℤ) {a s : Time} (has : a ≤ s) :
    IdentDistrib (fun ω => winAffineScore P N B u ν θ y ⟨(a, s), has⟩ ω)
      (fun ω => affineScore P N B u ν θ y (s - a) ω) P P := by
  have hmw : moveWindow a (initialWindow (s - a)) = (⟨(a, s), has⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · simp [moveWindow, initialWindow]
    · simp only [moveWindow, initialWindow]
      exact add_tsub_cancel_of_le has
  have h1 := winAffineScore_moveWindow_identDistrib h u ν θ y a (initialWindow (s - a))
  rw [hmw] at h1
  have h2 : (fun ω => winAffineScore P N B u ν θ y (initialWindow (s - a)) ω) =
      fun ω => affineScore P N B u ν θ y (s - a) ω :=
    funext fun ω => winAffineScore_initialWindow P N B u ν θ y (s - a) ω
  rw [h2] at h1
  exact h1

/-- A1c (`hn`) first-moment bound and integrability on a suffix window `(a, s]`
at slope offset `θ` (`|θ| ≤ hfrac`), with duration `s - a` read in `Time`. -/
lemma suffix_abs_integral_le_of_hn {α : unitInterval} (hα : 0 < (α : ℝ))
    {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B)
    (C_N : ℝ) (hd : NearbySpec.{v} C_N)
    {u ν hfrac T : ℝ} (hfrac_pos : 0 < hfrac)
    (hvel : ∀ θ : ℝ, |θ| ≤ hfrac → velocity P N (marks ∘ B) (u + θ) =
      velocity P N (marks ∘ B) u + ν * θ)
    (hT : (1 : ℝ) ≤ T) {a s : Time} (has : a ≤ s)
    (hsT : ((s - a : Time) : ℝ) ≤ T) {θ : ℝ} (hθ : |θ| ≤ hfrac) (y : ℤ) :
    Integrable (fun ω => winAffineScore P N B u ν θ y ⟨(a, s), has⟩ ω) P ∧
      (∫ ω, |winAffineScore P N B u ν θ y ⟨(a, s), has⟩ ω| ∂P) ≤
        C_N * horizonScale (affineMean P N B u) T := by
  obtain ⟨hint, hval⟩ := hd α hα S P N B h u ν hfrac hfrac_pos hvel T hT (s - a) hsT θ hθ y
  have hid := winAffineScore_window_identDistrib h u ν θ y has
  refine ⟨hid.integrable_iff.mpr hint, ?_⟩
  have hint_eq := (hid.comp (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable).integral_eq
  simp only [Function.comp_def] at hint_eq
  rw [hint_eq]
  exact hval

/-- Centred `pay` for a specific `passage` weight is at most the window score. -/
lemma centred_pay_le_winAffineScore {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) {u ν θ : ℝ} {y x q : ℤ} {w : Window}
    (ω : S) (hn : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) w.val.1 w.val.2 x y = (↑q : WithBot ℤ)) :
    (q : ℝ) + (u + θ) * ((x : ℝ) - y) -
      ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) ≤
      winAffineScore P N B u ν θ y w ω := by
  have hle := pay_mem_lineScore_le (u := u + θ) hn he hpass
  unfold winAffineScore
  linarith

/-- If both scores at offsets `±hfrac` on a piece are at most `C₂L`, then the piece
contributes at most `C₂L - (hfrac/2)|w|` to the first-conjunct inner expression. -/
lemma firstInner_le_of_two_scores {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) {u ν hfrac : ℝ} {y x q : ℤ} {a s : Time}
    (C₂L : ℝ) (has : a ≤ s) (hfrac_pos : 0 < hfrac) (ω : S) (g : ℝ)
    (hg : g = velocity P N (marks ∘ B) u)
    (hn : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) a s x y = (↑q : WithBot ℤ))
    (h1 : winAffineScore P N B u ν hfrac y ⟨(a, s), has⟩ ω ≤ C₂L)
    (h2 : winAffineScore P N B u ν (-hfrac) y ⟨(a, s), has⟩ ω ≤ C₂L) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
      hfrac / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)| ≤ C₂L := by
  subst g
  have hp1 := centred_pay_le_winAffineScore P N B (u := u) (ν := ν) (θ := hfrac)
    (y := y) (x := x) (q := q) (w := ⟨(a, s), has⟩) (ω := ω) (hn := hn) (he := he) (hpass := hpass)
  have hp2 := centred_pay_le_winAffineScore P N B (u := u) (ν := ν) (θ := -hfrac)
    (y := y) (x := x) (q := q) (w := ⟨(a, s), has⟩) (ω := ω) (hn := hn) (he := he) (hpass := hpass)
  have e1 : (q : ℝ) + (u + hfrac) * ((x : ℝ) - y) -
      (((s : ℝ) - (a : ℝ)) * (velocity P N (marks ∘ B) u + ν * hfrac)) =
      ((q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u) +
        hfrac * ((x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))) := by ring
  have e2 : (q : ℝ) + (u + -hfrac) * ((x : ℝ) - y) -
      (((s : ℝ) - (a : ℝ)) * (velocity P N (marks ∘ B) u + ν * (-hfrac))) =
      ((q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u) -
        hfrac * ((x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))) := by ring
  have hp1' : ((q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u) +
      hfrac * ((x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))) ≤ C₂L := by
    have h := hp1.trans h1
    linarith [e1]
  have hp2' : ((q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u) -
      hfrac * ((x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))) ≤ C₂L := by
    have h := hp2.trans h2
    linarith [e2]
  have hw : ((q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - (a : ℝ)) * velocity P N (marks ∘ B) u) +
      hfrac * |(x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))| ≤ C₂L := by
    rcases le_total (0 : ℝ) ((x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact hp1'
    · rw [abs_of_nonpos hneg]
      linarith
  have hsmall : hfrac / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))| ≤
      hfrac * |(x : ℝ) - y - ν * ((s : ℝ) - (a : ℝ))| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

end AffineTails
end TetrominoDeposition.Speed
