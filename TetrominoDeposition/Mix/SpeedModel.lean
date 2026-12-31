/-
Le Chen. Every diagram has a copy on the model space `Film`, with the same speed, the same laws
of single scores and the same envelope constants. Used by part C of unit F3.
-/
module

public import TetrominoDeposition.Mix.ScaleModel
public import TetrominoDeposition.Mix.ScoreBias
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma score_zero (s u : ℝ) (y : ℤ) : X.score 0 s u y = fun ω =>
    X.d * scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical s) ω - X.drift * s := by
  funext ω
  have : X.slab 0 s = initialWindow (X.physical s) := by
    apply Subtype.ext
    simp [Diagram.slab, Diagram.physical, moveWindow, initialWindow]
  simp only [Diagram.score, this]
  rfl

/-- The copy of a diagram on the model space. -/
theorem film_copy : ∃ Y : Diagram Film, Y.N = frames ∧ Y.B = flags ∧ Y.speed = X.speed ∧
    ∀ (s u : ℝ) (y : ℤ), IdentDistrib (X.score 0 s u y) (Y.score 0 s u y) X.law Y.law := by
  obtain ⟨ρ,hp,hr,-⟩ := build_model X.clocks
  let Y : Diagram Film := ⟨X.α,X.pos,ρ,hp,frames,flags,hr⟩
  refine ⟨Y,rfl,rfl,?_,fun s u y => ?_⟩
  · funext u
    change velocity ρ frames (marks ∘ flags) (u / X.d) / X.d - X.drift = _
    rw [← velocity_model X.clocks hr]
    rfl
  · rw [score_zero, score_zero]
    exact (gain_equiv X.clocks hr (X.physical s) (u / X.d) y).comp
      (u := fun x : ℝ => X.d * x - X.drift * s) (by fun_prop)

variable {X} {T : Type*} [MeasurableSpace T] {Y : Diagram T}

lemma margin_copy (h : Y.speed = X.speed) {b a : ℝ} : Margin X b a ↔ Margin Y b a := by
  simp only [Margin, h]

lemma usable_copy (h : Y.speed = X.speed)
    (hd : ∀ (s u : ℝ) (y : ℤ), IdentDistrib (X.score 0 s u y) (Y.score 0 s u y) X.law Y.law)
    {H : TailParameters} {a q K : ℝ} (hK : K ∈ Usable X H a q) : K ∈ Usable Y H a q := by
  refine ⟨hK.1,fun s hs w hw y x hx => ?_⟩
  have := hK.2 s hs w hw y x hx
  rw [h]
  refine le_of_eq_of_le ?_ this
  have hm : MeasurableSet {z : ℝ | x < |z - s * X.speed w|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (congrArg ENNReal.toReal ((hd s w y).measure_mem_eq hm)).symm

lemma mean_copy
    (hd : ∀ (s u : ℝ) (y : ℤ), IdentDistrib (X.score 0 s u y) (Y.score 0 s u y) X.law Y.law)
    (s u : ℝ) : X.mean s u = Y.mean s u := (hd s u 0).integral_eq

lemma deficit_copy (h : Y.speed = X.speed)
    (hd : ∀ (s u : ℝ) (y : ℤ), IdentDistrib (X.score 0 s u y) (Y.score 0 s u y) X.law Y.law)
    (s u : ℝ) : deficit X s u = deficit Y s u := by
  rw [deficit, deficit, h, mean_copy hd]

/-- What is used of F1, at slopes inside (-b,b), with one constant. -/
theorem deficit_bounds.{v} (b : ℝ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u : ℝ), |u| ≤ b →
      (0 ≤ s → 0 ≤ deficit X s u) ∧ (1 ≤ s → deficit X s u ≤ C * √(s * Real.log (2 + s))) := by
  obtain ⟨C,hC,h⟩ := uniformScore.{v} b (zero_le_one.trans hb)
  refine ⟨C,hC,fun S _ X s u hu => ?_⟩
  obtain ⟨-,-,-,h4,h5⟩ := (h S X).2.1 u hu
  exact ⟨fun hs => sub_nonneg.mpr (h4 s hs),h5 s⟩

end TetrominoDeposition.Mix
