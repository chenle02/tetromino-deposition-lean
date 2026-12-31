/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma velocity_model (hc : MarkedClocks α P N M) (hρ : MarkedClocks α ρ frames flags) :
    velocity P N (marks ∘ M) = velocity ρ frames (marks ∘ flags) := by
  funext b
  unfold velocity lineSpeed
  congr 2
  funext i
  rw [(gain_equiv hc hρ _ b 0).integral_eq]

lemma usable_model (hc : MarkedClocks α P N M) (hρ : MarkedClocks α ρ frames flags)
    (hk : H.K ∈ usable P N M H a q) : H.K ∈ usable ρ frames flags H a q := by
  refine ⟨hk.1,?_⟩
  intro t ht b hb z x hx
  have he := hk.2 t ht b hb z x hx
  unfold scoreError at he ⊢
  rw [velocity_model hc hρ] at he
  have hm : MeasurableSet {y : ℝ | x < |y - t * velocity ρ frames (marks ∘ flags) b|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hh := (gain_equiv hc hρ t b z).measure_mem_eq hm
  exact (congrArg ENNReal.toReal hh).symm.trans_le he

def readyFilm (f : Film) := good (frames f) ∧ exactDepth (frames f)

lemma film_ready (hρ : MarkedClocks α ρ frames flags) :
    ∀ᵐ f ∂ρ, readyFilm f := search_event (cell_inputs hρ).1

def filmScore (T : Time) (w : ℝ) (f : Film) := recordScore T w (tape f)

lemma score_film (T : Time) (w : ℝ) (f : Film) :
    filmScore T w f = scoreFromZero frames (marks ∘ flags) .output w 0 T f := by
  rw [filmScore,tape_eq]
  rfl

lemma film_score_ae (hρ : MarkedClocks α ρ frames flags) (T : Time) (w : ℝ) :
    AEMeasurable (filmScore T w) ρ := by
  simp_rw [show filmScore T w = _ from funext (score_film T w)]
  exact lineScore_ae (cell_inputs hρ) _ _ _ _

end Chord

end TetrominoDeposition.Cell
