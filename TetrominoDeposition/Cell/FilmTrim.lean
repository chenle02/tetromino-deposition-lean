/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.OnePiece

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

def initialCap (f : Film) (t : Time) (w b V R Z : ℝ) :=
  ∀ z : ℤ, |(z:ℝ)-b| ≤ R^4*Z →
    lineScore (frames f) f.val.2 z (initialWindow t) .output w ≤ V

lemma trim_film (hf : readyFilm f) (hg : readyFilm (late (d+d) f))
    (hu : partitionControl (frames f) f.val.2 v a w ν C A R h D Z
      (T+(d+d)) (T+(d+d)) 1)
    (he : initialCap f (d+d) w (ν*T) (2*(d:ℝ)*v w+e) R Z) :
    trimBound f T d w (v w) e := by
  obtain ⟨x,k,hk,hp⟩ := winner_reward hf (T+(d+d)) w
  obtain ⟨cs,hcs⟩ := hk
  obtain ⟨z,l,b,i,j,hj,hi,_,rfl⟩ := cut_route bot_le (le_add_self : d+d ≤ T+(d+d)) hcs
  have h₁ := junction_position hu ⟨cs,hcs⟩ hp le_add_self (y:=i) (z:=z) ⟨b,hi⟩
    (by rw [add_sub_cancel_left]; exact ⟨l,hj⟩)
  have h₂ : |(z:ℝ)-ν*T| ≤ R^4*Z := by
    simpa [relativeSite] using h₁
  have h₃ : piecePay w x z i ≤ 2*(d:ℝ)*v w+e :=
    (leg.to_output (v:=initialWindow (d+d)) (x:=x) (y:=z) (u:=w)
      (p:=piecePay w x z i) (b:=f.val.2) ⟨i,best_weight hf.1 bot_le ⟨b,hi⟩,rfl⟩
        hf.1 hf.2).trans (he z h₂)
  have h₄ : crossed (excerpt (d+d) T f) T z 0 w (piecePay w z 0 j) := by
    apply (cross_iff hf).mpr
    rw [add_comm (d+d) T]
    exact ⟨j,best_weight hf.1 le_add_self ⟨l,hj⟩,rfl⟩
  have h₅ := cross_score hg h₄
  rw [pay_add w x z] at hp
  unfold trimBound
  linarith only [hp,h₃,h₅]

end Chord

end TetrominoDeposition.Cell
