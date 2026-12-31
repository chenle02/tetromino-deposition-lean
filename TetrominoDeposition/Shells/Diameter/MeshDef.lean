/-
Le Chen. Exponent and power thresholds for passing to every layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerPos
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

def meshExponent (S : Scales) (d : ℝ) :=
  min (cutExponent S d / 2) (S.a * (cutExponent S d / 8))

def meshCount (S : Scales) (M d : ℝ) : ℕ := ⌈M^(cutExponent S d/4)⌉₊

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

lemma mesh_pos (h : S.Physical v) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) :
    0 < meshExponent S d ∧ meshExponent S d ≤ cutExponent S d := by
  have hc := (power_pos h hd).2.1
  exact ⟨lt_min (half_pos hc) (mul_pos h.a_pos (by positivity)),
    (min_le_left _ _).trans (half_le_self hc.le)⟩

structure MeshReady (S : Scales) (M d : ℝ) : Prop where
  base : 1 ≤ M
  short : 2 ≤ M^(1-cutExponent S d/4)
  cut : 3*S.R^2 ≤ M^(1*S.a*2-d-meshExponent S d)
  piece : 3*S.R^2 ≤ M^(cutExponent S d/4*S.a*2-eta S d-meshExponent S d)

lemma mesh_ready (h : S.Physical v) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) :
    ∀ᶠ M : ℝ in atTop, MeshReady S M d := by
  have hp {r : ℝ} (hr : 0 < r) (A : ℝ) : ∀ᶠ M : ℝ in atTop, A ≤ M^r :=
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop A)
  obtain ⟨_,hc,hc',_⟩ := power_pos h hd
  have he : meshExponent S d ≤ S.a * (cutExponent S d/8) := min_le_right _ _
  have hh : eta S d ≤ S.a * (cutExponent S d/4) := min_le_right _ _
  have hs : 0 < 1-cutExponent S d/4 := by linarith only [hc']
  have hu : 0 < 1*S.a*2-d-meshExponent S d := by
    linarith only [he,hd.2.trans_le (min_le_left _ _),h.a_pos,mul_lt_mul_of_pos_left hc' h.a_pos]
  have hv : 0 < cutExponent S d/4*S.a*2-eta S d-meshExponent S d := by
    linarith only [he,hh,mul_pos h.a_pos hc]
  filter_upwards [eventually_ge_atTop (1:ℝ),hp hs 2,hp hu (3*S.R^2),hp hv (3*S.R^2)]
    with M hM hs' hu' hv' using ⟨hM,hs',hu',hv'⟩

end TetrominoDeposition.Shells.Diameter
