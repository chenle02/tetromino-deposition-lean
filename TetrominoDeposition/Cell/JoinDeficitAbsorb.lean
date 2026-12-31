/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

lemma absorb {θ e f d s v S M U V m b G p t : ℝ}
    (hθ : 0 < θ) (he : 0 ≤ 1-e-2*θ) (ht : t = f+p) (hp : p ≤ G)
    (hj : S/2*M ≤ U+f-d*v)
    (hf : (1-e)*(f+s*v) ≤ m+b+θ*S*(1+M)+V) :
    (1-e-2*θ)*(t-G-d*v) ≤ m-(d+s)*v+e*((d+s)*v)+b+θ*S+V+2*θ*U := by
  have hl := mul_le_mul_of_nonneg_left (show t-G ≤ f by linarith only [ht,hp]) he
  linarith only [hl,hf,mul_le_mul_of_nonneg_left hj hθ.le]

lemma finish {r m l v t d S : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ S)
    (hm : 0 ≤ t*v-m)
    (hh : r*(l-m-d*v) ≤ m-t*v + S/50) :
    2*(t*v-m) ≤ (d+t)*v-l+S/20 := by
  have hl : r*(2*(t*v-m)-((d+t)*v-l)) ≤ S/50 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hr' hm]
  by_contra! h
  have he := mul_lt_mul_of_pos_left
    (show S/20 < 2*(t*v-m)-((d+t)*v-l) by linarith only [h])
    (by linarith only [hr] : 0 < r)
  linarith only [he,hl,mul_le_mul_of_nonneg_right hr hs,hs]

end JoinDeficit

end TetrominoDeposition.Cell
