/-
Le Chen. T:sh-order, I4a. Auxiliary bounds in the proof of UprightEnvelope. Book, Chapter
20, following SQ1. Adapted from Sh/Scales/PartsTarget.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget
public import TetrominoDeposition.Sh.AnchorTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

universe u

/-- Q0 and I1–I3. The deterministic U2 path layer is already a theorem. -/
def Inputs : Prop :=
  AnchorLayer.{u} ∧ UprightGrowth.{u} ∧ UprightStationary.{u} ∧ (UprightMeanPower.{u} ∧ Upright.Tilts.NearZero.{u})
open Filter
open scoped Topology

/-- The speed of I1 agrees with the limiting mean of the path score.
Staying at the origin gives the lower bound one at zero slope. -/
lemma speed_laws (h : Inputs.{u}) :
    ∃ g : ℝ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
        Upright.Growth.speed P N = g ∧
        (∀ t e i, Integrable (Upright.field N t e i) P) ∧
        (∀ t e, Upright.Growth.mean P N t e ≤ t * g e) ∧
        (∀ e, Tendsto (fun t : Time => Upright.Growth.mean P N t e / t) atTop (𝓝 (g e))) ∧
        (∀ e, g (-e) = g e) ∧ ConvexOn ℝ univ g ∧ (∀ x y, |g x - g y| ≤ |x - y|) ∧
        1 ≤ g 0 := by
  obtain ⟨g,⟨he,hc,_,hs⟩,hl,_⟩ := h.2.1.2.1
  refine ⟨g,?_⟩
  intro Ω _ P _ N hn
  obtain ⟨eq,law⟩ := hs Ω P N hn
  refine ⟨funext eq,fun t e i => (law e).1 t i,fun t e => (law e).2.1 t,
    fun e => (law e).2.2,he,hc,hl,?_⟩
  obtain ⟨f,hf,_,_,_,hb⟩ := h.1.2.2.2.2.2.2.2 (3/4) (by constructor <;> norm_num)
  have eq0 : g 0 = f 0 := tendsto_nhds_unique (law 0).2.2 (hf Ω P N hn .output 0 0).2
  rw [eq0]
  exact (le_max_left _ _).trans (hb 0).1

/-- A single speed, mean absolute deviation and pinned flat past. -/
structure Model (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)) : Prop where
  laws : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    Upright.Growth.speed P N = g ∧ ∀ t : Time, Upright.Growth.mad P N t 0 = L t
  attains : Upright.Equilibrium.Attains.{u} 0 ν
  gain : Upright.Equilibrium.Gain.{u} (g 0) ν
  past : Upright.Tilts.CommonPast.{u} 0 ν
  convex : ConvexOn ℝ univ g
  lip : ∀ x y, |g x - g y| ≤ |x - y|
  even : ∀ x, g (-x) = g x
  positive : ∀ b : ℝ, 0 < b → 0 < g b - g 0
  speed : 1 ≤ g 0

/-- Use only the square-root consequence of E:sh-scales-7. -/
def Regular (g : ℝ → ℝ) (L B h : Time → ℝ) (cap : ℝ) : Prop :=
  cap ∈ Ioc (0 : ℝ) 1 ∧ Upright.Scale.Envelope g L B h cap ∧
    ∃ K : ℝ, 0 < K ∧ ∀ T : Time, 1 ≤ T → B T ≤ K * Real.sqrt T

/-- E:sh-scales-1 at one horizon r with arbitrary height H and slope l. -/
def Tails (v : ℝ) (r : Time) (H l C c : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ z : ℝ, 1 ≤ z →
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ H / l) →
      P.real {ω | Upright.Scale.Excess (N ω) r J v H l z} ≤ C * Real.exp (-(c * z))) ∧
    ∀ p : Time, p ≤ r →
      P.real {ω | z * H < (p : ℝ) * v - Upright.field N p 0 0 ω} ≤ C * Real.exp (-(c * z))

/-- A separate connection estimate for each integer input in range. -/
def Connect (v : ℝ) (τ : Time) (D w C : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ x : ℤ, |(x : ℝ)| ≤ w →
    P.real {ω | best (3/4) (N ω) full 0 τ x 0 < ↑((τ : ℝ) * v - C * D)} ≤ 1 / 4

/-- S1 except the entire-path estimate. -/
def Terminal (v : ℝ) (B h : Time → ℝ) : Prop :=
  ∃ (C c : ℝ) (τ : Time → Time), 0 < C ∧ 0 < c ∧ ∀ T : Time, 1 ≤ T →
    (τ T : ℝ) ≤ C * T ∧ Tails.{u} v T (B T) (h T) C c ∧
    Connect.{u} v (τ T) (B T) (Upright.Scale.reach B h T) C

def Ratios (B h : Time → ℝ) : Prop :=
  ∃ C c ζ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ζ ∧ Upright.Scale.Ratios B h C c ζ

/-- Q4a. Initialization first. Only the second projection needs the terminal tails. -/
def EnvelopeAndRatios : Prop :=
  Inputs.{u} →
  (∃ g L ν, Model.{u} g L ν ∧ ∀ cap ∈ Ioc (0 : ℝ) 1, ∃ B h, Regular g L B h cap) ∧
  (∀ g L ν, Model.{u} g L ν → ∀ B h cap, Regular g L B h cap →
    Terminal.{u} (g 0) B h → Ratios B h)

/-- Flat positive part over all integer outputs in a closed box. -/
def rise (n : Counts) (r : Time) (w v : ℝ) : ℝ :=
  sSup ((fun y : ℤ => max (score (3/4) n full y (Cell.initialWindow r) .output 0 -
    (r : ℝ) * v) 0) '' {y : ℤ | |(y : ℝ)| ≤ w})

/-- E:sh-scales-8. The tests use the same duration and height for both signs. -/
def Tests (v η : ℝ) (r : Time) (H l : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ p : Time, p ≤ r → (∫ ω, |Upright.field N p 0 0 ω - (p : ℝ) * v| ∂P) ≤ H) ∧
    Real.sqrt (∫ ω, (rise (N ω) r (H / l) v) ^ 2 ∂P) ≤ H ∧
    P.real {ω | H < (Upright.field N r l 0 ω - (r : ℝ) * v) +
      (Upright.field N r (-l) 0 ω - (r : ℝ) * v)} ≤ η

/-- Q4b. The two tails and E:sh-scales-9 at arbitrary test scales. -/
def FlatPathTest : Prop :=
  Inputs.{u} → ∀ g L ν, Model.{u} g L ν →
  ∃ η A C c : ℝ, η ∈ Ioo (0 : ℝ) 1 ∧ 0 < A ∧ 0 < C ∧ 0 < c ∧
    ∀ r : Time, 1 ≤ r → ∀ H : ℝ, 1 ≤ H → ∀ l ∈ Ioc (0 : ℝ) 1,
      Tests.{u} (g 0) η r H l →
      Tails.{u} (g 0) r H l C c ∧ (r : ℝ) * (g (l / 4) - g 0) ≤ A * H

/-- D_r for a single T and K. -/
def budget (B : Time → ℝ) (T : Time) (K : ℝ) (r : Time) : ℝ :=
  K * B T * ((r : ℝ) / T) ^ (1 / 8 : ℝ)

def localSlope (g : ℝ → ℝ) (cap : ℝ) (r : Time) (D : ℝ) : ℝ :=
  sSup {l : ℝ | l ∈ Icc 0 cap ∧ (r : ℝ) * (g l - g 0) ≤ D}

/-- E:sh-scales-11 simultaneously at every real age in [1,T]. -/
def Admissible (g : ℝ → ℝ) (B : Time → ℝ) (cap : ℝ) (T : Time) (K : ℝ) : Prop :=
  ∀ r ∈ Icc 1 T,
    let D := budget B T K r
    let w := D / localSlope g cap r D
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      (∫ ω, max ((r : ℝ) * g 0 - Upright.field N r 0 0 ω) 0 ∂P) +
        Real.sqrt (∫ ω, (rise (N ω) r w (g 0)) ^ 2 ∂P) ≤ D

/-- A choice on the counts through r. The start has mean in the desired
direction. Its best reward is finite with an exponential shortfall tail. -/
def Choice (v : ℝ) (r : Time) (D w C c sign : ℝ) : Prop :=
  ∃ f : Counts → ℤ, Measurable f ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let Z := fun ω => f (fun i t => N ω i (min t r))
      Integrable (fun ω => (Z ω : ℝ)) P ∧
      (∀ᵐ ω ∂P, best (3/4) (N ω) full 0 r (Z ω) 0 ≠ ⊥) ∧
      c * w ≤ sign * (∫ ω, (Z ω : ℝ) ∂P) ∧
      (∀ z : ℝ, 1 ≤ z →
        P.real {ω | z * w < |(Z ω : ℝ)| ∨
          best (3/4) (N ω) full 0 r (Z ω) 0 < ↑((r : ℝ) * v - z * D)} ≤ C * Real.exp (-(c * z)))

/-- Conclusions available on every admissible horizon. The time used to
steer is chosen before the input site and before the clock space. -/
def Auxiliary (g : ℝ → ℝ) (B : Time → ℝ) (cap : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ T : Time, 1 ≤ T → ∀ K : ℝ, 1 ≤ K → Admissible.{u} g B cap T K →
    ∀ r ∈ Icc 1 T,
      let D := budget B T K r
      let l := localSlope g cap r D
      let w := D / l
      Tails.{u} (g 0) r D l C c ∧
      (l < cap → Choice.{u} (g 0) r D w C c 1 ∧ Choice.{u} (g 0) r D w C c (-1)) ∧
      ∃ τ : Time, (τ : ℝ) ≤ C * (r + D) ∧ Connect.{u} (g 0) τ D w C

/-- Q4c. The tests give two choices below the cap and E:sh-scales-12
at every scale, including scales where the cutoff equals the cap. -/
def ChoicesAndSteering : Prop :=
  Inputs.{u} → FlatPathTest.{u} → ∀ g L ν, Model.{u} g L ν →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ cap ∈ Ioc 0 δ, ∀ B h, Regular g L B h cap →
      Auxiliary.{u} g B cap

def BoundedMultiplier (g : ℝ → ℝ) (B : Time → ℝ) (cap : ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ T : Time, 1 ≤ T → ∃ K ∈ Icc 1 M, Admissible.{u} g B cap T K

/-- Q4d. A bounded multiplier and the estimates on the original scales. -/
def Multiplier : Prop :=
  Inputs.{u} → ∀ g L ν, Model.{u} g L ν → ∀ B h cap, Regular g L B h cap →
    Auxiliary.{u} g B cap → BoundedMultiplier.{u} g B cap ∧ Terminal.{u} (g 0) B h

/-- Q4e. Common inputs, exchange and the stationary comparison. -/
def StationaryComparison : Prop :=
  Inputs.{u} → ∀ g L ν, Model.{u} g L ν → ∀ B h cap, Regular g L B h cap →
    Auxiliary.{u} g B cap → BoundedMultiplier.{u} g B cap →
    Terminal.{u} (g 0) B h → Ratios B h →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → Upright.Scale.PastBounds P N ν (g 0) C B h

/-- Q4f. The entire path, for every maximizer. -/
def EntirePath : Prop :=
  Inputs.{u} → ∀ g L ν, Model.{u} g L ν → ∀ B h cap, Regular g L B h cap →
    Terminal.{u} (g 0) B h → Ratios B h →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ T : Time, 1 ≤ T → ∀ z : ℝ, 1 ≤ z →
        P.real {ω | Upright.Scale.Escape (N ω) T (C * z * Upright.Scale.reach B h T)} ≤ C * Real.exp (-(c * z))

/-- Assembly to the I4a conclusion. -/
def FromParts : Prop :=
  EnvelopeAndRatios.{u} → FlatPathTest.{u} → ChoicesAndSteering.{u} →
  Multiplier.{u} → StationaryComparison.{u} → EntirePath.{u} →
  AnchorLayer.{u} → UprightGrowth.{u} → UprightStationary.{u} → (UprightMeanPower.{u} ∧ Upright.Tilts.NearZero.{u}) →
  UprightEnvelope.{u}

end TetrominoDeposition.Sh.UprightScales
