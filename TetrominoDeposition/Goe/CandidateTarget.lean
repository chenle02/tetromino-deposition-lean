/-
Le Chen. T:goe-flat, statement only: the candidate field. Along a subsequence of
any scales n → ∞ the interpolated rewards converge in law on every box, and the limit has the
properties of L:goe-compact. Book, Chapter 18 (E:goe-compact-1, E:goe-compact-2,
E:goe-compact-3).
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget
public import TetrominoDeposition.Goe.CompactTarget
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The properties of the field -/

/-- What L:goe-compact says of the limit K alone. The clauses named as in `Evolution` are the
same. The strip is stated for the outputs and, as `strip_input`, for the inputs in an interval.
Agreement on rectangles and the Brownian input are not here: they are later units. -/
structure CandidateField (P : Measure Ω) (K : Ω → Field) : Prop where
  measurable : Measurable K
  /-- Only s < t matters. -/
  off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0
  continuous : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
    {p | p.1.1 < p.2.1}
  translation : ∀ a b : ℝ, IdentDistrib (fun ω s x t y => K ω (s + a) (x + b) (t + a) (y + b)) K P P
  /-- Reflection in space. -/
  reflection : IdentDistrib (fun ω s x t y => K ω s (-x) t (-y)) K P P
  slabs : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), Monotone r →
    iIndepFun (fun (i : Fin n) ω => slab (r i.castSucc) (r i.succ) (K ω)) P
  composition : ∀ s r t : ℝ, s < r → r < t → ∀ᵐ ω ∂P, ∀ x y : ℝ,
    IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y)
  strip : QuadraticStrip P (stepsOf K)
  strip_input : QuadraticStrip P (transposed (stepsOf K))

/-! ### The convergence -/

/-- **K is the limit of the rewards along the scales n.** On every box |s|, |x|, |t|, |y| ≤ M,
t - s ≥ η, the interpolants I_n converge in law to K for uniform convergence, and the actual
rewards at all real cuts and sites are uniformly close to I_n in probability, where a missing
reward counts as an infinite error. The boxes exhaust the set s < t. -/
structure LatticeLimit {T : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool) (c : ℝ) (n : ℕ → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field) : Prop where
  boxes : ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 →
    ∃ (I : ℕ → T × T → C(spaceTimeBox M η, ℝ)) (L : Ω → C(spaceTimeBox M η, ℝ)),
      (∀ m w z, I m w z = rescaledField (wholeAxis N A w) c (n m) z) ∧
      (∀ ω z, L ω z = K ω (z.1 0) (z.1 1) (z.1 2) (z.1 3)) ∧
      TendstoInDistribution I atTop L (fun _ => μ.prod μ) P
  close : ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun m => (μ.prod μ) {w | FarFromField (wholeAxis N A w) c (n m) M η ε})
      atTop (𝓝 0)

/-- The time h_n = 2^⌈log₂ n⌉ / n, for which n h_n is a power of two. -/
def dyadicTime (n : ℝ) : ℝ := 2 ^ ⌈Real.logb 2 n⌉ / n

/-! ### The target -/

/-- **The candidate field**, L:goe-compact. At every positive fraction, for the flat speed v(0),
every sequence of scales n → ∞ has one subsequence along which the times h_n converge to some
h in [1,2] and the rewards converge on all boxes to one field with the stated properties. -/
def CandidateTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{0} α v →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool), MarkedClocks α μ N A →
    ∀ n : ℕ → ℝ, (∀ m, 0 < n m) → Tendsto n atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∃ h ∈ Icc (1 : ℝ) 2, Tendsto (fun m => dyadicTime (n (φ m))) atTop (𝓝 h)) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (K : Ω → Field), CandidateField P K ∧ LatticeLimit μ N A (v 0) (n ∘ φ) P K

end TetrominoDeposition.Goe
