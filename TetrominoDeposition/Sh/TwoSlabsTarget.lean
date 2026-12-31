/-
Le Chen. T:sh-order. Two successive slabs (0,t] and (t,2t] with one walk: the
laws of the samples and what the doubling takes from them, for a move reward ρ in [0,1]. Book,
Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.ResponseTarget
public import TetrominoDeposition.Endgame.TripleFarTarget
public import TetrominoDeposition.Endgame.TripleRestrictionTarget
public import TetrominoDeposition.Ages.Stationary

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame
open Ages (repin)

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rewards into y over (s,t] less (t-s) v, with a flag for the inputs that reach y. -/
def rowAt (ρ v : ℝ) (N : Ω → Counts) (s t : Time) (y : ℤ) (ω : Ω) : Offers.Row := fun i =>
  match best ρ (N ω) full s t i y with
  | ⊥ => (false, 0)
  | (q : ℝ) => (true, q - ((t : ℝ) - s) * v)

/-- The second row, the walk, its gains at age n at every site and its gain at age 2n at zero.
Both gains start at time zero. -/
def slabMiddle (ρ v : ℝ) (N : Ω → Counts) (n : ℕ) (w : Profile ℝ × Ω) : Triple.MiddleSample :=
  (rowAt ρ v N n (2 * (n : Time)) 0 w.2, w.1, fun y => gainAt ρ v N n y w,
    gainAt ρ v N (2 * (n : Time)) 0 w)

/-- The walk with the first slab alone, which has the law of a fresh walk and the second slab. -/
def slabFresh (ρ v : ℝ) (N : Ω → Counts) (n : ℕ) (w : Profile ℝ × Ω) : Triple.FreshSample :=
  (rowAt ρ v N 0 n 0 w.2, w.1, gainAt ρ v N n 0 w)

/-- The costs of confining whole paths to radius ⌊r/8⌋ about their outputs. -/
def slabCuts (ρ : ℝ) (N : Ω → Counts) (n r : ℕ) (w : Profile ℝ × Ω) : Triple.CutGain → ℝ
  | .zero => lossAt ρ N .path n 0 (r / 8 : ℕ) w
  | .two => lossAt ρ N .path (2 * (n : Time)) 0 (r / 8 : ℕ) w
  | .plus => lossAt ρ N .path n r (r / 8 : ℕ) w
  | .minus => lossAt ρ N .path n (-(r : ℤ)) (r / 8 : ℕ) w

def slabFar (ρ v : ℝ) (N : Ω → Counts) (n r : ℕ) (w : Profile ℝ × Ω) : Triple.FarSample :=
  let e := Triple.readEnds r (slabMiddle ρ v N n w)
  (e.1, e.2, slabCuts ρ N n r w)

/-- The laws of the samples at each integer n. -/
structure TwoSlabLaws where
  /-- the rows of the first slab, one for each output -/
  rows : ℕ → Measure Offers.Rows
  /-- the row into zero -/
  row : ℕ → Measure Offers.Row
  /-- the height at time n from the walk, pinned at zero -/
  pinned : ℕ → Gaussian.Law
  middle : ℕ → Measure Triple.MiddleSample
  fresh : ℕ → Measure Triple.FreshSample
  /-- the walk and its gain at zero at age n -/
  age : ℕ → Measure Triple.AgeSample
  far : ℕ → Measure Triple.FarSample

/-- The laws on a given clock space, with r(n) the radius of the confinement. -/
def twoSlabLaws (ρ v : ℝ) (ν : Gaussian.Law) (r : ℕ → ℕ) (P : Measure Ω) (N : Ω → Counts) :
    TwoSlabLaws where
  rows n := P.map fun ω y => rowAt ρ v N 0 n y ω
  row n := P.map (rowAt ρ v N 0 n 0)
  pinned n := (ν.prod P).map fun w => repin (run ρ (N w.2) full 0 w.1 n)
  middle n := (ν.prod P).map (slabMiddle ρ v N n)
  fresh n := (ν.prod P).map (slabFresh ρ v N n)
  age n := (ν.prod P).map fun w => (w.1, gainAt ρ v N n 0 w)
  far n := (ν.prod P).map (slabFar ρ v N n (r n))

namespace TwoSlabLaws

/-- No sample is lost: `Measure.map` is zero for a function that is not measurable. -/
def Probable (L : TwoSlabLaws) : Prop :=
  ∀ n, IsProbabilityMeasure (L.rows n) ∧ IsProbabilityMeasure (L.row n) ∧
    IsProbabilityMeasure (L.pinned n) ∧ IsProbabilityMeasure (L.middle n) ∧
    IsProbabilityMeasure (L.fresh n) ∧ IsProbabilityMeasure (L.age n) ∧
    IsProbabilityMeasure (L.far n)

/-- One array of rows serves the stationary law σ, which it returns, and the walk ν. -/
def FirstSlab (L : TwoSlabLaws) (b : ℕ → ℝ) (σ ν : Gaussian.Law) : Prop :=
  ∀ d₀ e : ℝ, 0 < d₀ → 0 < e →
    Offers.First b d₀ e L.rows σ (fun _ => σ) ∧ Offers.First b d₀ e L.rows ν L.pinned

/-- The second row is independent of the pinned middle profile and has the law of the first,
and every row reaches zero from some input within any radius. -/
def SecondSlab (L : TwoSlabLaws) (ν : Gaussian.Law) : Prop :=
  ∀ n, Triple.Split (L.middle n) (L.fresh n) (L.row n) (L.pinned n) ν ∧
    ∀ r : ℕ, ∀ᵐ a ∂L.row n, (Offers.sites r a).Nonempty

/-- The moments at the scales b and √r, the losses, and the relations between the ages. The two
independence relations and the mean zero are for the confined gains. -/
def Estimates (L : TwoSlabLaws) (b : ℕ → ℝ) (r : ℕ → ℕ) : Prop :=
  let ω := fun n => (L.middle n).map (Triple.readMiddle (r n))
  let ω' := fun n => (L.fresh n).map (Triple.readFresh (r n))
  Triple.Gains ω ω' b ∧ Triple.Endpoints ω ω' r ∧ Triple.RapidLosses ω ω' ∧
    Triple.Ages L.middle L.fresh L.age ∧ Triple.Cuts r L.middle L.far ∧
    Triple.Separated L.far

end TwoSlabLaws

/-- The pinned law σ returns after any integer time, up to a constant. -/
def SlabInvariant (ρ : ℝ) (σ : Gaussian.Law) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ n : ℕ,
      HasLaw (fun w : Profile ℝ × Ω => repin (run ρ (N w.2) full 0 w.1 n)) σ (σ.prod P)

/-- Unit W7. The laws come before the clock space, so the constants in the estimates do too. The
hypotheses on σ and ν are the parts of W4 that are used. -/
def TwoSlabs : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (b : ℝ → ℝ) (A C c t₀ : ℝ), 1 ≤ A → 0 < C → 0 < c →
    SlabScale b A t₀ →
    ∀ (σ : Gaussian.Law) [IsProbabilityMeasure σ], Offers.Pinned σ → Oscillation σ →
      SlabInvariant.{u} ρ σ → GainMoments.{u} ρ v b C c t₀ σ → ConfinedPaths.{u} ρ v b C c t₀ σ →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν] (d : ℝ≥0), 0 < d → Gaussian.Walk ν d →
      GainMoments.{u} ρ v b C c t₀ ν → ConfinedPaths.{u} ρ v b C c t₀ ν →
    ∀ ε : ℝ, 0 < ε →
      let β := fun n : ℕ => b n
      let r := Doubling.radius β ε
      ∃ L : TwoSlabLaws, L.Probable ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          twoSlabLaws ρ v ν r P N = L ∧ L.SecondSlab ν ∧
          (∀ m s : ℕ, Triple.ageCov L.age m s = slabGainCov ρ v ν P N m s) ∧
          (SlabTails ρ v b C c t₀ P N → L.FirstSlab β σ ν ∧ L.Estimates β r)

end TetrominoDeposition.Sh
