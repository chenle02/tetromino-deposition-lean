/-
Le Chen. P:sh-chord A3, Chapter 20. Use fresh records after fixing the old one. The sections
argument requires no measurable choice of the positions of a maximizing route. Adapted from
Cell/FreshTest and RefreshSymmetry.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Link
public import TetrominoDeposition.Cell.FailureSections

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (WithinCost cost_sections tiltLoss)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def uniformLinks (ρ : Measure Film) (s : Time) (v : ℝ → ℝ) (o a w E e Y : ℝ) :=
  ∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E →
    WithinCost ρ Y (fun f => links f s v o a e x y)

def refreshBound (t s T : Time) (w c : ℝ) (p : Film × Film) :=
  filmScore T w p.1 ≤ filmScore T w (refresh t s p.1 p.2)+c

lemma refresh_bound (hc : Inputs μ ρ frames labels) (ht : t+s+l = T)
    (hl : uniformLinks ρ s v o a w E e Y) (hy : 0 ≤ Y)
    (hh : WithinCost ρ Y (fun f => pieceChoice f T t s l v o a w E c)) :
    WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T (o+w) (c+54*e)) := by
  have hm := film_score_ae hc T (o+w)
  have hm₁ := hm.comp_quasiMeasurePreserving (measurePreserving_fst (μ:=ρ) (ν:=ρ)).quasiMeasurePreserving
  have h₂ := refresh_mp hc t s
  have hm₂ := hm.comp_quasiMeasurePreserving h₂.quasiMeasurePreserving
  refine cost_sections ?_ hh hy ?_
  · simp only [refreshBound,not_le]
    exact nullMeasurableSet_lt (hm₂.add aemeasurable_const) hm₁
  have hs := Measure.ae_ae_of_ae_prod (h₂.quasiMeasurePreserving.ae (film_ready hc))
  filter_upwards [hs] with f hf
  intro hw
  obtain ⟨x,y,hx,h⟩ := refresh_test ht hw e
  apply (hl x y hx).mp
  filter_upwards [hf,film_ready hc] with g hg hg'
  exact h g hg' hg

lemma refresh_two_sided (hc : Inputs μ ρ frames labels)
    (h : WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w c)) :
    WithinCost (ρ.prod ρ) (4*Y)
      (fun p => |filmScore T w p.1-filmScore T w (refresh t s p.1 p.2)| ≤ c) := by
  have h' := h.pull (swap_film_mp hc t s)
  refine ((h.both h').relax (by linarith : Y+Y+(Y+Y) ≤ 4*Y)).mp ?_
  refine Eventually.of_forall ?_
  rintro ⟨f,g⟩ ⟨h₁,h₂⟩
  simp only [refreshBound,swapFilm,refresh_inverse] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

def outsideSame (t s l : Time) (f g : Film) :=
  early t f = early t g ∧ excerpt (t+s) l f = excerpt (t+s) l g

lemma refresh_equal (ht : t+s+l = T) (h : outsideSame t s l f g)
    (hf : readyFilm (refresh t s f z₀)) (hg : readyFilm (refresh t s g z₀)) (w : ℝ) :
    filmScore T w (refresh t s f z₀) = filmScore T w (refresh t s g z₀) := by
  have h₁ : early t (refresh t s f z₀) = early t (refresh t s g z₀) := by
    rw [refresh_early,refresh_early,h.1]
  have h₂ : excerpt t s (refresh t s f z₀) = excerpt t s (refresh t s g z₀) := by
    rw [refresh_middle,refresh_middle]
  have h₃ : excerpt (t+s) l (refresh t s f z₀) = excerpt (t+s) l (refresh t s g z₀) := by
    rw [(outside_refresh t s l f z₀).2,(outside_refresh t s l g z₀).2,h.2]
  exact (score_three hf hg ht h₁ h₂ h₃ w).antisymm
    (score_three hg hf ht h₁.symm h₂.symm h₃.symm w)

end TetrominoDeposition.Sh.Link.MarkReplace
