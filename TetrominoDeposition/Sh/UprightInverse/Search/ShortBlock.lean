/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/ShortBlock.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.EndpointBound
public import TetrominoDeposition.Sh.UprightInverse.Search.GradientShift
public import TetrominoDeposition.Sh.UprightInverse.Search.Bounds
public import TetrominoDeposition.Cell.ScaleShortfallBlock
public import TetrominoDeposition.Cell.ShortfallCover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical
open Cell.Shortfall (near oscillation_le)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The fourth-moment consequence of the spatial estimate for the flat field. -/
def ShortOscillation (P : Measure Ω) (N : Ω → Counts) (t : Time) (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
    let U := fun ω => Cell.shortOsc n y (fun i => field N t 0 i ω)
    Integrable (fun ω => U ω ^ 4) P ∧ (∫ ω, U ω ^ 4 ∂P) ≤ K * (n : ℝ)^2

lemma short_site_eq (hN : Clocks P N) (t : Time) (z : ℤ) (r : ℝ) :
    P.real {ω | field N t 0 z ω < r} = P.real {ω | field N t 0 0 ω < r} := by
  have h := flat_identDistrib hN t z 0
  rw [zero_add] at h
  exact congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_Iio (a := r)))

lemma short_diameter {n : ℕ} {B : ℝ} (hn : (n : ℝ) ≤ B^2) (z : ℤ) :
    ∀ i ∈ {y | near n z y}, ∀ j ∈ {y | near n z y}, |(i : ℝ) - j| ≤ 2 * B^2 := by
  intro i hi j hj
  have hi' : -(n:ℝ) ≤ (i:ℝ)-z ∧ (i:ℝ)-z ≤ n := by
    exact_mod_cast (show -(n:ℤ) ≤ i-z ∧ i-z ≤ n from hi)
  have hj' : -(n:ℝ) ≤ (j:ℝ)-z ∧ (j:ℝ)-z ≤ n := by
    exact_mod_cast (show -(n:ℤ) ≤ j-z ∧ j-z ≤ n from hj)
  rw [abs_le]
  constructor <;> linarith only [hi'.1,hi'.2,hj'.1,hj'.2,hn]

/-- No association of the oscillation event is needed. Discard its exceptional
set and the upper-tail exception first, then interpolate the two ceilings. -/
lemma short_block (hN : Clocks P N) {t : Time} {n : ℕ} {z : ℤ} {v B δ θ u ρ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (he : θ * (u + δ) = δ / 2)
    (hs : ρ + ρ ≤ P.real {ω | field N t 0 z ω < (t:ℝ)*v - 2*δ*B})
    (ho : P.real {ω | δ*B < Cell.shortOsc n z (fun i => field N t 0 i ω)} ≤ ρ/2)
    (hp : P.real {ω | inverseExcess (N ω) t {y | near n z y} v B u} ≤ ρ/2) :
    ρ ≤ P.real {ω | endpointBound (N ω) t {y | near n z y}
      (fun x y => (t:ℝ)*v - δ/2*B - θ/2*|(x:ℝ)-y|/B)} := by
  let J := {y | near n z y}
  let E := {ω | endpointBound (N ω) t J (fun x y => (t:ℝ)*v - δ/2*B - θ/2*|(x:ℝ)-y|/B)}
  let F := {ω | δ*B < Cell.shortOsc n z (fun i => field N t 0 i ω)}
  let G := {ω | inverseExcess (N ω) t J v B u}
  have h : ρ + ρ ≤ P.real (E ∪ (F ∪ G)) := by
    refine hs.trans (Cell.real_event_le ?_)
    filter_upwards [Cell.search_event hN] with ω hω
    intro hw
    by_cases hf : ω ∈ F
    · exact Or.inr (Or.inl hf)
    by_cases hg : ω ∈ G
    · exact Or.inr (Or.inr hg)
    left
    intro y hy x q hq
    let X := fun i => field N t 0 i ω
    have h₁ : q ≤ X y := (best_le_run hω.1 hq).trans_eq (run_eq_score hω.1 t y)
    have h₂ := oscillation_le (y := z) (i := y) (n := n) X hy
    have h₃ : Cell.shortOsc n z X ≤ δ*B := le_of_not_gt hf
    have h₄ : X z < (t:ℝ)*v - 2*δ*B := hw
    have hl : q - (t:ℝ)*v ≤ -δ*B := by linarith only [h₁,h₂,h₃,h₄]
    have hu : q - (t:ℝ)*v + |(x:ℝ)-y|/(2*B) ≤ u*B := by
      refine le_of_not_gt fun h' => hg ⟨0,bot_le,y,hy,x,q,hq,?_⟩
      simpa using h'
    have hpen := Cell.ScaleShortfall.combine hθ hθ' he hl hu
    linarith only [hpen]
  change ρ ≤ P.real E
  change P.real F ≤ ρ/2 at ho
  change P.real G ≤ ρ/2 at hp
  linarith only [h,ho,hp,measureReal_union_le (μ := P) E (F ∪ G),
    measureReal_union_le (μ := P) F G]

end TetrominoDeposition.Sh.Upright.Inverse.Search
