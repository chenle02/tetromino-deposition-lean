/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FailureSections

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

def uniformLinks (ρ : Measure Film) (s : Time) (v : ℝ → ℝ) (a w E e Y : ℝ) :=
  ∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E →
    WithinCost ρ Y (fun f => links f s v a e x y)

def refreshBound (t s T : Time) (w c : ℝ) (p : Film × Film) :=
  filmScore T w p.1 ≤ filmScore T w (refresh t s p.1 p.2)+c

lemma refresh_bound (hc : MarkedClocks α ρ frames flags) (ht : t+s+l = T)
    (hl : uniformLinks ρ s v a w E e Y) (hy : 0 ≤ Y)
    (hh : WithinCost ρ Y (fun f => pieceChoice f T t s l v a w E c)) :
    WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w (c+54*e)) := by
  have hm := film_score_ae hc T w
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

end Chord

end TetrominoDeposition.Cell
