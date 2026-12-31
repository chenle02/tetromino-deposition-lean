/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/Root.lean,
AnchorInverseTarget.lean and AnchorSpatialMomentsTarget.lean for the bar with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Cell.PhysicalScaleBounds
public import TetrominoDeposition.Sh.UprightScales.CommonLaw
public import TetrominoDeposition.Sh.AnchorProof
import TetrominoDeposition.Cell.Bits
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell Cell.PhysicalScale Shells.Variables
open _root_.TetrominoDeposition.Speed (grad)

universe u

/-- The unique positive root at each positive duration, with the growth properties of Chapter 20.
The width is b(t)². -/
def RootSpec (g b : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t →
    0 < b t ∧ t * (g (1 / b t) - g 0) = b t ∧
    ∀ a : ℝ, 0 < a → t * (g (1 / a) - g 0) = a → a = b t) ∧
  ContinuousOn b (Ioi 0) ∧ StrictMonoOn b (Ioi 0) ∧ Tendsto b atTop atTop ∧
  AntitoneOn (fun t => b t ^ 2 / t) (Ioi 0)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The output time s is fixed. One event tests all earlier cuts r
and all finite passages from x to an output y in J. -/
def inverseExcess (n : Counts) (s : Time) (J : Set ℤ) (v B z : ℝ) : Prop :=
  ∃ r : Time, r ≤ s ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
    best (3/4) n full r s x y = ↑q ∧
    z * B < q - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B)

/-- E:sh-variance-3, first two lines, at the scale of horizon T.
For a shorter terminal time use the corresponding suffix of length s.
The lower tail tests only one duration and one output at a time. -/
def RootSpecTails (P : Measure Ω) (N : Ω → Counts) (v : ℝ) (b : ℝ → ℝ)
    (C c t₀ : ℝ) : Prop :=
  ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ s : Time, s ≤ T → ∀ z : ℝ, 1 ≤ z →
    let B := b T
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * B ^ 2) →
      let E := {ω | inverseExcess (N ω) s J v B z}
      NullMeasurableSet E P ∧ P.real E ≤ C * Real.exp (-(c * z))) ∧
    ∀ y : ℤ,
      let E := {ω | z * B < (s : ℝ) * v - run (3/4) (N ω) full 0 0 s y}
      NullMeasurableSet E P ∧ P.real E ≤ C * Real.exp (-(c * z))

/-- A slab of duration t starting at a, recentered at output y.
Only increments in (a,a+t] are read. -/
def anchorSlab (n : Counts) (a t : Time) (y : ℤ) : Counts :=
  fun i r => n (i + y) (a + min r t) - n (i + y) a

/-- At fixed duration and direction, one slab record and one shared
coin determine a whole word. The direction flag true means positive. -/
abbrev SignedRule := Time → Bool → Counts × Bool → List ℤ

/-- Path choices in I9. Measurability uses the fibres of the countable
word space. Z is input minus output, Q is the reward of this very word. -/
def SignedRules (choose : SignedRule) (v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t : ℝ) →
    (∀ (dir : Bool) (w : List ℤ), MeasurableSet {p | choose t dir p = w}) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (a : Time) (y : ℤ),
        let μ := P.prod (bernoulliMeasure true false unitInterval.half)
        let word := fun (dir : Bool) (p : Ω × Bool) =>
          choose t dir (anchorSlab (N p.1) a t y, p.2)
        let Z := fun dir p => (word dir p).sum
        let Q := fun dir p => reward (3/4) (word dir p)
        let B := b t
        let W := B ^ 2
        (∀ᵐ p ∂μ, ∀ dir, moves (3/4) (N p.1) full a y (Ioc a (a + t))
          (word dir p) (y + Z dir p) (Q dir p)) ∧
        (∀ dir, Integrable (fun p => (Z dir p : ℝ)) μ) ∧
        c * W ≤ (∫ p, (Z true p : ℝ) ∂μ) ∧ (∫ p, (Z false p : ℝ) ∂μ) ≤ -(c * W) ∧
        ∀ dir,
          let E := fun p => Real.exp (c * (|(Z dir p : ℝ)| / W +
            max ((t : ℝ) * v - Q dir p) 0 / B))
          Integrable E μ ∧ (∫ p, E p ∂μ) ≤ C

/-- E:sh-variance-3, last line. Use the same clocks for both evolutions
and the independent pinned profile from I3. -/
def GradientEstimate (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ))
    (b : ℝ → ℝ) (C t₀ : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t : ℝ) →
    let D := fun p : Profile ℝ × Ω =>
      |grad (run (3/4) (N p.2) full 0 p.1 t) 0 - Equilibrium.bond N t 0 0 p.2|
    Integrable D (ν.prod P) ∧ (∫ p, D p ∂ν.prod P) ≤ C / b t

/-- E:sh-variance-1, first line. Flat scores in units of four cells. -/
def FlatBounds (C : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      let X := fun ω => Upright.field N t 0 n ω - Upright.field N t 0 0 ω
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ C q * √(n : ℝ)

/-- E:sh-variance-1, second line, for every pinned law supplied at
slope zero by I3. Its lower constant is independent of the order. -/
def PastBounds (c : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ ν : Measure (Profile ℝ), Equilibrium.Attains.{u} 0 ν → Tilts.CommonPast.{u} 0 ν →
    ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
      let Y := fun p : Profile ℝ => p n
      let m := ∫ p, |Y p| ∂ν
      let L := lpNorm Y (ENNReal.ofReal q) ν
      MemLp Y (ENNReal.ofReal q) ν ∧ c * √(n : ℝ) ≤ m ∧ m ≤ L ∧ L ≤ C q * √(n : ℝ)

/-- What I1 and I3 say about the common speed at slope zero. -/
structure SpeedData (g : ℝ → ℝ) : Prop where
  speed : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → Growth.speed P N = g ∧
      (∀ (t : Time) (e : ℝ) (i : ℤ), Integrable (Upright.field N t e i) P) ∧
      ∀ (t : Time) (e : ℝ), Growth.mean P N t e ≤ t * g e
  convex : ConvexOn ℝ univ g
  even : ∀ e, g (-e) = g e
  lip : ∀ e f, |g e - g f| ≤ |e - f|
  lower : 1 ≤ g 0
  gain : StrictSpeedGain g

/-- Clocks exist in every universe. -/
lemma clocks_exist : ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧ ∃ N : S → Counts, Clocks P N := by
  obtain ⟨S, m, P, hP, N, B, h⟩ := bits_exist.{u} 1
  exact ⟨S, m, P, hP, N, h.1⟩

/-- The model in I4 has the supplied speed on all spaces. -/
lemma with_speed (hi : UprightScales.Inputs.{u}) {g : ℝ → ℝ} (hs : Upright.Speed.{u} g) :
    SpeedData.{u} g ∧ ∃ L ν, UprightScales.Model.{u} g L ν := by
  obtain ⟨f,L,ν,hm⟩ := UprightScales.common_model hi
  obtain ⟨S,ms,Q,hq,M,hM⟩ := clocks_exist.{u}
  have eq : f = g := (hm.laws S Q M hM).1.symm.trans (funext (hs.2.2.2 S Q M hM).1)
  subst f
  refine ⟨⟨?_,hm.convex,hm.even,hm.lip,hm.speed,hm.positive⟩,L,ν,hm⟩
  intro Ω _ P _ N hn
  obtain ⟨he,hl⟩ := hs.2.2.2 Ω P N hn
  exact ⟨funext he,fun t e i => (hl e).1 t i,fun t e => (hl e).2.1 t⟩

/-- **The inverse scale of I9**, for the speed of I1 and I3. -/
theorem rootSpec {g : ℝ → ℝ} (h : SpeedData.{u} g) : RootSpec g (invScale g) := by
  have hk : Continuous (kappa g) := kappa_continuous fun x y =>
    (h.lip x y).trans (le_mul_of_one_le_left (abs_nonneg _) (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith))
  have hp := fun t ht => invScale_pos h.convex hk h.gain (t := t) ht
  refine ⟨fun t ht => ⟨hp t ht, invScale_inverse h.convex hk h.gain t ht, fun a ha e => ?_⟩,
    invScale_continuousOn h.convex hk h.gain, fun s hs t ht hst => ?_,
    invScale_tendsto_atTop h.convex hk h.gain, fun s hs t ht hst => ?_⟩
  · have : invArg g t = 1 / a := by
      refine invArg_eq_of_spec h.convex h.gain (one_div_pos.mpr ha) ?_
      have e' : t * kappa g (1 / a) = a := e
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff ha.ne' (ne_of_gt ht)]
      linarith
    rw [invScale_eq_inv_of_pos ht, this, one_div, inv_inv]
  · rw [invScale_eq_inv_of_pos hs, invScale_eq_inv_of_pos ht]
    exact (inv_lt_inv₀ (invArg_pos h.convex hk h.gain hs) (invArg_pos h.convex hk h.gain ht)).mpr
      (invArg_strictAntiOn h.convex hk h.gain hs ht hst)
  · have hs' : (0 : ℝ) < s := hs
    have ht' : (0 : ℝ) < t := ht
    have r := invScale_sqrt_ratio h.convex hk h.gain hs' hst
    have r' := pow_le_pow_left₀ (div_pos (hp t ht') (hp s hs')).le r 2
    rw [Real.sq_sqrt (div_pos ht' hs').le, div_pow,
      div_le_div_iff₀ (pow_pos (hp s hs') 2) hs'] at r'
    change invScale g t ^ 2 / t ≤ invScale g s ^ 2 / s
    rw [div_le_div_iff₀ ht' hs']
    linarith

end TetrominoDeposition.Sh.Upright.Inverse
