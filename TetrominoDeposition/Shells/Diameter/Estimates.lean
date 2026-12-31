/-
Le Chen. Common form of the three bounds before fixing the small scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.MeshDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- Bounds in M before the conversion back to T. Only the
physical scale and duration threshold enter the small scale. -/
def Estimates (μ : Measure AxisZ) (S : Scales) (J K d : ℝ) : Prop :=
  ∃ C t₀ : ℝ, 1 ≤ C ∧ S.t₀ ≤ t₀ ∧
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, t₀ ≤ s → M ≤ s →
    ∀ a : ℝ, ∀ n : ℕ, ∀ l : Layout n,
      l.fits (M^J * S.W (s*M)) (K*S.W (s*M)) →
      Uniform μ (C*M^(-meshExponent S d)) (Hits a (s*M) (S.B s) l) ∧
      Uniform μ (C*M^(-meshExponent S d))
        (Wide a (s*M) (S.B s) (M^(-meshExponent S d)*S.W (s*M)) l) ∧
      ∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        Uniform μ (C*M^(-cutExponent S d))
          (WideAt a (s*M) (S.B s) (M^d*S.W s) c l)

/-- The polynomial allowance can be enlarged before fixing M. -/
def Family (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ J : ℝ, 1 ≤ J → ∀ d ∈ Ioo (0:ℝ) (min S.a (1/4)), Estimates μ S J K d

lemma pick_d {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    ∃ d, d ∈ Ioo (0:ℝ) (min S.a (1/4)) :=
  exists_between (lt_min h.a_pos (by norm_num))

end TetrominoDeposition.Shells.Diameter
