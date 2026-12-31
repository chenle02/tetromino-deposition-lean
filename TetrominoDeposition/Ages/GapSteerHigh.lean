/-
Le Chen. A high input site transfers to a nearby output on successful steering. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapRowEvents
public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Ages.SteerPass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma affine_bound {x y : ℝ} (n : ℕ) (hx : |x| ≤ A) (hy : |y| ≤ δ*Y.W n) :
    x*y*Y.H n ≤ A*δ*Y.B n := by
  have hA := (abs_nonneg _).trans hx
  have hH := G.H_pos (Y.one n)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,← Y.WH G n,← mul_assoc (A*δ),mul_assoc A δ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) hA) hH.le

include G in
lemma steer_high {i j : ℤ} {ω : Ω} {P : Profile ℝ} {η M r : ℝ} (n : ℕ)
    (hω : good (X.N ω)) (hd : Cell.exactDepth (X.N ω)) (hP : P 0 = 0)
    (hi : ε*Y.B n < Y.dev n P i) (hij : |(i:ℝ)-j| ≤ δ*Y.W n)
    (hj : |(j:ℝ)| ≤ (A+1)*Y.W n)
    (hs : ω ∈ X.success 0 t 0 (δ*Y.B n) i j)
    (hM : |Y.S n P| ≤ M) (he : |Y.S n (after X t (P,ω))-Y.S n P| ≤ η)
    (hu : |Y.dev n (after X t (P,ω)) j| ≤ r*Y.B n)
    (hc : |X.current t 0 (P,ω)| ≤ r*Y.B n)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε) : False := by
  obtain ⟨q,hq,hq'⟩ := hs
  have h₁ := Y.affine_bound G n hM ((abs_sub_comm (j:ℝ) i).le.trans hij)
  have h₂ := Y.affine_bound G n he hj
  have hw := (evolve_output G.line hω hd t P j).1 i q hq
  replace hu := (abs_le.mp hu).2
  replace hc := (abs_le.mp hc).2
  have hscale := mul_le_mul_of_nonneg_right hε (G.B_pos (Y.one n)).le
  simp only [dev,affine,after,repin,current,hP] at hi hu hc h₂
  linarith only [hi,h₁,h₂,hw,hu,hc,hq',hscale]

end GapRow

end Diagram

end TetrominoDeposition.Ages
