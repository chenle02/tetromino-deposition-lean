/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmProbe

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

lemma cross_iff (hf : readyFilm f) :
    crossed (excerpt t s f) s x y w p ↔ leg (frames f) f.val.2 t (t+s) x y w p := by
  simp only [crossed,probe_excerpt hf,leg,piecePay]

lemma cross_early (hf : readyFilm f) :
    crossed (early t f) t x y w p ↔ leg (frames f) f.val.2 0 t x y w p := by
  simpa only [excerpt,late_zero,zero_add] using
    (cross_iff (t:=0) (s:=t) (x:=x) (y:=y) (w:=w) (p:=p) hf)

lemma cross_join (hf : readyFilm f) (h₁ : crossed (early t f) t x y w p)
    (h₂ : crossed (excerpt t s f) s y z w q) :
    crossed (early (t+s) f) (t+s) x z w (p+q) :=
  (cross_early hf).mpr (leg.join hf.1 bot_le le_self_add
    ((cross_early hf).mp h₁) ((cross_iff hf).mp h₂))

lemma cross_score (hf : readyFilm f) (h : crossed (early T f) T x 0 w p) :
    p ≤ filmScore T w f :=
  ((cross_early hf).mp h).to_output (v:=initialWindow T) hf.1 hf.2

lemma cross_start (hf : readyFilm f) (T : Time) (w : ℝ) :
    ∃ x, crossed (early T f) T x 0 w (filmScore T w f) :=
  ⟨_,(cross_early hf).mpr (winning_leg hf.1 hf.2 f.val.2 (initialWindow T) 0 .output w)⟩

lemma cross_cut (hf : readyFilm f) (h : crossed (early (t+s) f) (t+s) x y w p) :
    ∃ z u v, crossed (early t f) t x z w u ∧ crossed (excerpt t s f) s z y w v ∧
      p ≤ u+v := by
  obtain ⟨z,u,v,h₁,h₂,h₃⟩ := ((cross_early hf).mp h).cut hf.1
  exact ⟨z,u,v,(cross_early hf).mpr h₁,(cross_iff hf).mpr h₂,h₃⟩

lemma cross_begin_roll (hf : readyFilm f) (h : crossed (early t f) t x y w p) (k : ℤ) :
    crossed (early t (roll k f)) t (x+k) (y+k) w p := by
  have h' : crossed (excerpt 0 t f) t x y w p := by rwa [excerpt,late_zero]
  simpa only [excerpt,late_zero,roll_early] using crossed.roll hf h' k

end Chord

end TetrominoDeposition.Cell
