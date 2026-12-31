/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridEnds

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

def links (f : Film) (s : Time) (v : ℝ → ℝ) (a e : ℝ) (x y : ℤ) :=
  ∃ k ∈ weightsAt (frames f) f.val.2 0 s x y,
    bestValue v a s ((x:ℝ)-y) - 54*e ≤ (k:ℝ)

lemma links.cross (hf : readyFilm f) (hs : links f s v a e x y) (w : ℝ) :
    ∃ p, crossed (early s f) s x y w p ∧
      (s:ℝ)*v w-tiltLoss v a s ((x:ℝ)-y) w-54*e ≤ p := by
  obtain ⟨k,hk,h⟩ := hs
  refine ⟨piecePay w x y k,(cross_early hf).mpr ⟨k,best_weight hf.1 bot_le hk,rfl⟩,?_⟩
  unfold tiltLoss objective piecePay
  linarith only [h]

lemma refresh_test (ht : t+s+l = T) (h : pieceChoice f T t s l v a w E c) (e : ℝ) :
    ∃ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E ∧
    ∀ g : Film, readyFilm g → readyFilm (refresh t s f g) → links g s v a e x y →
      filmScore T w f ≤ filmScore T w (refresh t s f g)+ (c+54*e) := by
  obtain ⟨z,x,y,p,r,hp,hr,hl,he⟩ := h
  refine ⟨x,y,hl,?_⟩
  intro g hg hu hm
  obtain ⟨q,hq,hq'⟩ := links.cross hg hm w
  have hb : threeCrossings (refresh t s f g) t s l w z x y p q r := by
    rw [threeCrossings,refresh_early,refresh_middle,(outside_refresh t s l f g).2]
    exact ⟨hp,hq,hr⟩
  linarith only [he,hq',bound_three hu ht hb]

end Chord

end TetrominoDeposition.Cell
