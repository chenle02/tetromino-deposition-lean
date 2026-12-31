/-
Le Chen. The ordinary failure estimate relative to a successful request. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.LevelPairs
public import TetrominoDeposition.Shells.Common.ScaleProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
  {u b W y B m L h ξ K : ℝ}

def Fit (μ : Measure AxisZ) (v B W m ξ K u y b L h : ℝ) : Prop :=
  ∀ E, Reads (Reaches v u b W h y) E → K⁻¹ ≤ μ.real E ∧
    ∀ H, Reads (Requirements v B W m u y b L h) H →
      μ.real (E \ H) ≤ ξ/2 * μ.real E

lemma relative_failure {δ : ℝ} {E F : Set AxisZ}
    (hb : 0 < b) (hw : 4 ≤ W) (hx : 0 < h-m*B) (hl : 0 < L)
    (hδ : 2*δ ≤ ξ/2)
    (he : Reads (Reaches (D.v 0) u b W h y) E)
    (hf : Reads (Reaches (D.v 0) u b W (h-m*B) y) F)
    (hmass : K⁻¹ ≤ D.μ.real E)
    (hr : 10000*(D.μ.real F)^2 ≤ δ*D.μ.real E)
    (hp : D.P.real {ω | ¬ Limits (D.v 0) u b y W L (D.f ω)} ≤ δ*D.μ.real E) :
    Fit D.μ (D.v 0) B W m ξ K u y b L h := by
  intro E' he'
  rw [← D.measures he he']
  refine ⟨hmass,?_⟩
  intro H hH
  rw [← D.transport (he'.1.diff hH.1)]
  let A := {ω | ¬ Limits (D.v 0) u b y W L (D.f ω)}
  let T := {ω | Limits (D.v 0) u b y W L (D.f ω) ∧
      TwoUses (D.v 0) u (u+b) (3*W) (h-m*B) y y (D.f ω)}
  have hh : D.f ⁻¹' (E' \ H) ≤ᵐ[D.P] A ∪ T := by
    filter_upwards [D.reg] with ω hω hbad
    by_cases hlim : Limits (D.v 0) u b y W L (D.f ω)
    · right
      refine ⟨hlim,?_⟩
      by_contra hn
      apply hbad.2
      obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := (he'.2 _ hω.1).mp hbad.1
      refine (hH.2 _ hω.1).mpr ⟨⟨p,hp,h₁,h₂,?_,h₄⟩,hlim.1,hn,hlim.2⟩
      intro c hc
      exact (show |(p.site c:ℝ)-y| ≤ W from h₃ c hc).trans (le_add_of_nonneg_right zero_le_one)
    · exact .inl hlim
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh)).trans
    ((measureReal_union_le A T).trans ?_)
  have ht := (translated_pairs D hb hw hx hl hf).trans hr
  exact (add_le_add hp ht).trans (by
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right hδ measureReal_nonneg)

end TetrominoDeposition.Shells.Common
