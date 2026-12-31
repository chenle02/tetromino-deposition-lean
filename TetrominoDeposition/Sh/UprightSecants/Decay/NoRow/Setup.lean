/-
Le Chen. I4b, following SQ1 Q5d(c). Inputs used at the record scales. Adapted from this
project’s Ages modules, GapSetup, Gap, Stationary, GapRow, GapJensenDef. Adapted from
Sh/Decay/NoRow/Setup.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Field
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Ages.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

section
variable (X : Diagram Ω)

def leaves (t R : ℝ) : Set Ω :=
  {ω | Upright.Scale.Escape (X.N ω) (X.physical t) R}

def excess (t l D z : ℝ) (J : Set ℤ) : Set Ω :=
  {ω | ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ), X.HasScore 0 t 0 x y ω q ∧
    z*D < q - t*X.speed 0 + l/2 * |(x:ℝ)-y|}

def Tails (c C t l D : ℝ) : Prop :=
  ∀ z : ℝ, 1 ≤ z →
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ D/l) →
      X.law.real (X.excess t l D z J) ≤ C * Real.exp (-c*z)) ∧
    X.law.real {ω | z*D < t*X.speed 0 - X.score 0 t 0 0 ω} ≤ C * Real.exp (-c*z)

def FlatRatios (ζ C : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ T : ℝ, t ≤ T →
    let R := T/t
    R^((1:ℝ)/8) ≤ X.height T/X.height t ∧ X.height T/X.height t ≤ C * R^(1-ζ) ∧
    X.width T/X.width t ≤ C*R

def Pinned (ν : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ P ∂ν, P 0 = 0)

def Invariant (ν : Measure (Profile ℝ)) : Prop :=
  (∀ i : ℤ, Integrable (fun P => P i) ν ∧ (∫ P, P i ∂ν) = 0 ∧
    HasLaw (fun P => repin (shift i P)) ν ν) ∧
  ∀ t : ℝ, 0 ≤ t →
    HasLaw (fun z : Profile ℝ × Ω => repin (X.evolve t z.1 z.2)) ν (ν.prod X.law) ∧
    ∀ i, Integrable (X.current t i) (ν.prod X.law) ∧
      (∫ z, X.current t i z ∂ν.prod X.law) = 0

def StationaryBounds (ν : Measure (Profile ℝ)) (c C : ℝ) : Prop :=
  (∀ t : ℝ, 1 ≤ t → ∀ z : ℝ, 1 ≤ z →
    X.law.real (X.leaves t (C*z*X.width t)) ≤ C * Real.exp (-c*z)) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, (∫ z, |X.current t 0 z| ∂ν.prod X.law) ≤ C) ∧
  ∀ t : ℝ, 1 ≤ t →
    (∀ m : ℤ, (∫ P, |P m| ∂ν) ≤ C * (X.height t + |(m : ℝ)| * X.tilt t)) ∧
    (∫ z, |X.current t 0 z| ∂ν.prod X.law) ≤ C*X.height t ∧
    (∫ z, |grad (X.evolve t z.1 z.2) 0 - Upright.Equilibrium.bond X.N (X.physical t) 0 0 z.2| ∂ν.prod X.law)
      ≤ C*X.tilt t

end

structure GapSetup (X : Diagram Ω) (ν : Measure (Profile ℝ)) (cap : ℝ) where
  k : ℝ
  K : ℝ
  ζ : ℝ
  L : ℝ
  d : ℝ
  D : ℝ
  hk : 0 < k
  hK : 0 < K
  hζ : 0 < ζ
  hL : 0 < L
  hd : 0 < d
  hD : 0 < D
  line : LineInput.{v}
  kernel : X.KernelInput
  H_pos : ∀ {t}, 1 ≤ t → 0 < X.tilt t
  H_one : ∀ {t}, 1 ≤ t → X.tilt t ≤ 1
  B_lower : ∀ {t}, 1 ≤ t → t^(1/8:ℝ) ≤ X.height t
  tails : ∀ {t}, 1 ≤ t → X.Tails k K t (X.tilt t) (X.height t)
  connect : ∀ r : ℝ, 1 ≤ r → ∃ τ ∈ Icc 0 (K*r),
    ∀ x : ℤ, |(x:ℝ)| ≤ X.width r → 3/4 ≤ X.law.real (X.success 0 τ 0 (K*X.height r) x 0)
  ratios : X.FlatRatios ζ L
  stat : X.StationaryBounds ν d D
  limit : Pinned ν
  inv : X.Invariant ν

namespace GapSetup

variable {t : ℝ} (G : X.GapSetup ν cap)

include G in
lemma B_one (ht : 1 ≤ t) : 1 ≤ X.height t :=
  (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)).trans (G.B_lower ht)

include G in
lemma B_pos (ht : 1 ≤ t) : 0 < X.height t := zero_lt_one.trans_le (G.B_one ht)

include G in
lemma B_le_W (ht : 1 ≤ t) : X.height t ≤ X.width t :=
  (le_div_iff₀ (G.H_pos ht)).mpr (mul_le_of_le_one_right (G.B_pos ht).le (G.H_one ht))

include G in
lemma W_one (ht : 1 ≤ t) : 1 ≤ X.width t := (G.B_one ht).trans (G.B_le_W ht)

include G in
lemma W_pos (ht : 1 ≤ t) : 0 < X.width t := zero_lt_one.trans_le (G.W_one ht)

include G in
lemma WH (ht : 1 ≤ t) : X.width t * X.tilt t = X.height t :=
  div_mul_cancel₀ _ (G.H_pos ht).ne'

end GapSetup

structure GapRow (X : Diagram Ω) (ν : Measure (Profile ℝ)) (cap : ℝ) where
  time : ℕ → ℝ
  level : ℕ → ℕ
  one : ∀ n, 1 ≤ time n
  grow : Tendsto time atTop atTop
  record : ∀ n, X.height (time n) = 1+X.fluct (time n) 0
  lower : ∀ n, (2:ℝ)^(level n) ≤ X.width (time n)
  upper : ∀ n, X.width (time n) < 2*(2:ℝ)^(level n)
  point : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let t := time n
    let h := X.tilt t
    ∀ i : ℤ, |(i:ℝ)| ≤ A*X.width t →
      ν.real {P | ε*X.height t < |P i-rowSlope h (level n) P*i*h|} ≤ ε

namespace GapRow

variable {ν : Measure (Profile ℝ)} {cap : ℝ} (Y : X.GapRow ν cap)

abbrev B (n : ℕ) := X.height (Y.time n)
abbrev H (n : ℕ) := X.tilt (Y.time n)
abbrev W (n : ℕ) := X.width (Y.time n)
abbrev S (n : ℕ) := rowSlope (Y.H n) (Y.level n)

def gain (n : ℕ) := X.current (Y.time n) 0

def out (n : ℕ) (z : Profile ℝ × Ω) := repin (X.evolve (Y.time n) z.1 z.2)

def affine (n : ℕ) (P : Profile ℝ) (i : ℤ) := Y.S n P*i*Y.H n

def dev (n : ℕ) (P : Profile ℝ) (i : ℤ) := P i - Y.affine n P i

lemma WH (G : X.GapSetup ν cap) (n : ℕ) : Y.W n * Y.H n = Y.B n :=
  G.WH (Y.one n)
lemma mean_slope (G : X.GapSetup ν cap) (n : ℕ) :
    (∫ P, |Y.S n P| ∂ν) ≤ 3*G.D := by
  have ht := Y.one n
  have hp : 0 < (2:ℝ)^(Y.level n) := by positivity
  have hh := G.H_pos ht
  have hu := mul_le_mul_of_nonneg_right (Y.upper n).le hh.le
  rw [Y.WH G] at hu
  have hb := (G.stat.2.2 _ ht).1 ((2:ℤ)^Y.level n)
  simp only [S,rowSlope,abs_div,integral_div]
  rw [abs_of_pos (mul_pos hh hp),div_le_iff₀ (mul_pos hh hp)]
  push_cast at hb
  rw [abs_of_pos hp] at hb
  change (∫ P, |P _| ∂ν) ≤ G.D * (Y.B n + _ * Y.H n) at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hu G.hD.le]

lemma B_grow (G : X.GapSetup ν cap) : Tendsto Y.B atTop atTop :=
  tendsto_atTop_mono (fun n => G.B_lower (Y.one n))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp Y.grow)

lemma W_grow (G : X.GapSetup ν cap) : Tendsto Y.W atTop atTop :=
  tendsto_atTop_mono (fun n => G.B_le_W (Y.one n)) (Y.B_grow G)

end GapRow

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
