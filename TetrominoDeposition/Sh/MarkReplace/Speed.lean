/-
Le Chen. P:sh-chord A3, Chapter 20. The canonical model has the same physical velocity and
usable constants. Adapted from Cell/FilmSpeed.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Model

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (recordScore)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma velocity_model (hc : Inputs μ P N M) (hρ : Inputs μ ρ frames labels) :
    velocity P N M = velocity ρ frames labels := by
  funext b
  unfold velocity lineSpeed
  congr 2
  funext i
  rw [(gain_equiv hc hρ _ b 0).integral_eq]

lemma usable_model (hc : Inputs μ P N M) (hρ : Inputs μ ρ frames labels)
    (hk : H.K ∈ markUsable P N M o H a q) : H.K ∈ markUsable ρ frames labels o H a q := by
  refine ⟨hk.1,?_⟩
  intro t ht b hb z x hx
  have he := hk.2 t ht b hb z x hx
  unfold markError at he ⊢
  rw [velocity_model hc hρ] at he
  have hm : MeasurableSet {y : ℝ | x < |y - t * velocity ρ frames labels (o+b)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hh := (gain_equiv hc hρ t (o+b) z).measure_mem_eq hm
  exact (congrArg ENNReal.toReal hh).symm.trans_le he

def readyFilm (f : Film) := good (frames f) ∧ exactDepth (frames f)

lemma film_ready (hρ : Inputs μ ρ frames labels) :
    ∀ᵐ f ∂ρ, readyFilm f := search_event hρ.1

def filmScore (T : Time) (w : ℝ) (f : Film) := recordScore T w (tape f)

lemma score_film (T : Time) (w : ℝ) (f : Film) :
    filmScore T w f = scoreFromZero frames labels .output w 0 T f := by
  rfl

lemma film_score_ae (hρ : Inputs μ ρ frames labels) (T : Time) (w : ℝ) :
    AEMeasurable (filmScore T w) ρ := by
  simp_rw [show filmScore T w = _ from funext (score_film T w)]
  exact lineScore_ae hρ _ _ _ _

end TetrominoDeposition.Sh.Link.MarkReplace
