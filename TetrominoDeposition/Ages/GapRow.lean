/-
Le Chen. A sequence of nearly linear profiles on record scales. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapListEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- A sequence of record times along which each individual deterministic
site has a small deviation from the fitted slope, uniformly on bounded
multiples of the width. -/
structure GapRow (X : Diagram Ω) (ν : Measure (Profile ℝ)) (cap : ℝ) where
  time : ℕ → ℝ
  level : ℕ → ℕ
  one : ∀ n, 1 ≤ time n
  grow : Tendsto time atTop atTop
  record : ∀ n, X.envelope 0 (1/8) (time n) = 1+X.fluct (time n) 0
  lower : ∀ n, (2:ℝ)^(level n) ≤ X.width 0 (1/8) cap (time n)
  upper : ∀ n, X.width 0 (1/8) cap (time n) < 2*(2:ℝ)^(level n)
  point : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let t := time n
    let h := X.slope 0 (1/8) cap t
    ∀ i : ℤ, |(i:ℝ)| ≤ A*X.width 0 (1/8) cap t →
      ν.real {P | ε*X.envelope 0 (1/8) t < |P i-gapSlope h (level n) P*i*h|} ≤ ε

namespace GapRow

variable {ν : Measure (Profile ℝ)} {cap : ℝ} (Y : X.GapRow ν cap)

abbrev B (n : ℕ) := X.envelope 0 (1/8) (Y.time n)
abbrev H (n : ℕ) := X.slope 0 (1/8) cap (Y.time n)
abbrev W (n : ℕ) := X.width 0 (1/8) cap (Y.time n)
abbrev S (n : ℕ) := gapSlope (Y.H n) (Y.level n)

def gain (n : ℕ) := X.current (Y.time n) 0

def out (n : ℕ) (z : Profile ℝ × Ω) := repin (X.evolve (Y.time n) z.1 z.2)

def affine (n : ℕ) (P : Profile ℝ) (i : ℤ) := Y.S n P*i*Y.H n

def dev (n : ℕ) (P : Profile ℝ) (i : ℤ) := P i - Y.affine n P i

lemma WH (G : X.GapSetup ν cap) (n : ℕ) : Y.W n * Y.H n = Y.B n :=
  G.WH (Y.one n)

lemma mean_slope (G : X.GapSetup ν cap) (n : ℕ) :
    (∫ P, |Y.S n P| ∂ν) ≤ 3*G.D := G.slope_mean (Y.one n) (Y.upper n).le

lemma B_grow (G : X.GapSetup ν cap) : Tendsto Y.B atTop atTop :=
  tendsto_atTop_mono (fun n => envelope_lower G.scores G.zero_band (Y.one n))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp Y.grow)

lemma W_grow (G : X.GapSetup ν cap) : Tendsto Y.W atTop atTop :=
  tendsto_atTop_mono (fun n => G.B_le_W (Y.one n)) (Y.B_grow G)

end GapRow

end Diagram

end TetrominoDeposition.Ages
