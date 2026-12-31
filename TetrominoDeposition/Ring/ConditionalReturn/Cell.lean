/-
Le Chen. Projecting a confined join to a family of returns in one bin. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Geometry
public import TetrominoDeposition.Ring.ConditionalReturn.Concatenate
public import TetrominoDeposition.Ring.ConditionalJoin.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p z b u : ℝ} {s t : Time}

/-- The ring part of ConditionalJoin at D = 1, for the chosen width. -/
def ringJoin (P : Measure Ω) (N : Ω → Counts) (M : Ω → Cell.Bits)
    (L : ℕ) [NeZero L] (B : ℝ → ℝ) (v K p : ℝ) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ z u : ℝ, 1 ≤ u → K*u^p ≤ (t:ℝ) - s →
    let l := (t:ℝ) - s
    let w := B l
    let I := {x : ℤ | |(x:ℝ)-z| ≤ 1*w^2}
    let J := {x : ℤ | |(x:ℝ)-z| ≤ K*w^2*u^p}
    InjOn (fun x : ℤ => (x : ZMod L)) J →
      P.real {ω | ¬ joins I J (v*l-K*w*u^p) (traceRing (sliceWord L (N ω) (M ω) s t))} ≤
        K * Real.exp (-u)

/-- All lifts in one small bin have a return inside the large radius
around the individual lift. -/
def binReturns (z w b h : ℝ) (W : List (Letter L)) : Prop :=
  ∀ x : ℤ, |(x:ℝ)-z| ≤ w^2 →
    ∃ q ∈ confinedWeights W x (b^2/16), h ≤ (q:ℝ)

lemma cell_risk (h : ringJoin P N M L B v K p) (hst : s ≤ t) (z : ℝ)
    (hu : 1 ≤ u) (hL : b^2 ≤ (L:ℝ)) (hd : K*u^p ≤ (t:ℝ)-s)
    (hs : K*(B ((t:ℝ)-s))^2*u^p + (B ((t:ℝ)-s))^2 ≤ b^2/16) :
    let l := (t:ℝ)-s
    let w := B l
    P.real {ω | ¬ binReturns z w b (v*l-K*w*u^p) (sliceWord L (N ω) (M ω) s t)} ≤
      K * Real.exp (-u) := by
  intro l w
  have hpos : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hr : 2*(K*w^2*u^p) < (L:ℝ) := by
    change K*w^2*u^p + w^2 ≤ b^2/16 at hs
    linarith only [hs,hL,hpos,sq_nonneg w]
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    (h s t hst z u hu hd (inject_band hr))
  intro ω hbad hj
  apply hbad
  intro x hx
  have hx' : |(x:ℝ)-z| ≤ 1*w^2 := by simpa using hx
  obtain ⟨q,V,hV,hq,path⟩ := hj x hx' x hx'
  refine ⟨q,⟨V,path,?_⟩,hq⟩
  intro y hy
  refine (abs_sub_le _ z _).trans ((add_le_add (hV hy) ?_).trans hs)
  rwa [abs_sub_comm]

end TetrominoDeposition.Ring.Returns
