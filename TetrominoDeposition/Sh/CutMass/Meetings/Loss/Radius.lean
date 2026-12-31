/- Le Chen. V.1. A fixed small fraction of the width preserves half the site deficit. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Tail
public import TetrominoDeposition.Sh.Duration.GradientOsc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical Shells Anchor
open Shells.Variables (Scales)
open ProbabilityTheory
open scoped NNReal
open Sh.SlabCost (cost)

universe u

/-- A fourth moment at scale A bounds the mean cost of searching the
bin by 2A. The majorant works pointwise on the entire sample space. -/
lemma allowance (x : ℝ) {A : ℝ} (hA : 0 < A) : x ≤ A + x^4/A^3 := by
  rcases le_or_gt x A with hx | hx
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le hA.le
    rw [le_div_iff₀ (by positivity : 0 < A^3)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hx.le 3)
      (hA.trans hx).le).trans_eq (by ring)

lemma narrow (q9 : AnchorSpatialMoments.{u}) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ i : ℤ, ∀ B : ℝ, 0 < B →
          Integrable (anchorScore N t 0 i) P →
            let X := height N t i ⌊d*B^2⌋₊
            Integrable X P ∧ (∫ ω, X ω ∂P) ≤ (∫ ω, anchorScore N t 0 i ω ∂P) + e*B/2 := by
  obtain ⟨⟨_,_,_,_,_,_,hK,hflat,_⟩,_⟩ := q9
  obtain ⟨C,hC,hfour⟩ := Duration.flat_osc_four hK hflat
  let d := min 1 ((e/4)^4/C)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hsmall : C*d^2 ≤ (e/4)^4 := by
    have h₁ : d*C ≤ (e/4)^4 := (le_div_iff₀ hC).mp (min_le_right _ _)
    have h₂ : d^2 ≤ d := by simpa [sq] using mul_le_mul_of_nonneg_left hd₁ hd.le
    exact (mul_le_mul_of_nonneg_left h₂ hC.le).trans (by rwa [mul_comm])
  refine ⟨d,hd,hd₁,?_⟩
  intro Ω _ P _ N hn t ht i B hB hi X
  let n := ⌊d*B^2⌋₊
  by_cases hn₀ : n = 0
  · change ⌊d*B^2⌋₊ = 0 at hn₀
    dsimp only [X]
    rw [hn₀,height_zero]
    exact ⟨hi,le_add_of_nonneg_right (by positivity)⟩
  let A := e/4*B
  have hA : 0 < A := by unfold A; positivity
  let U := fun ω => Cell.shortOsc n i (fun j => anchorScore N t 0 j ω)
  obtain ⟨hu,hu'⟩ := hfour Ω P N hn t ht n (Nat.one_le_iff_ne_zero.mpr hn₀) i
  have h₄ : (∫ ω, U ω ^ 4 ∂P) ≤ A^4 := by
    have hfloor : (n:ℝ) ≤ d*B^2 := Nat.floor_le (by positivity)
    refine hu'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) hfloor 2) hC.le).trans ?_)
    calc
      C*(d*B^2)^2 = C*d^2*B^4 := by ring
      _ ≤ (e/4)^4*B^4 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = A^4 := (mul_pow _ _ _).symm
  let Z := fun ω => A + U ω ^ 4 / A^3
  have hz : Integrable Z P := (integrable_const _).add (hu.div_const _)
  have hZ : (∫ ω, Z ω ∂P) ≤ e*B/2 := by
    unfold Z
    rw [integral_add (integrable_const _) (hu.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have hdiv : (∫ ω, U ω ^ 4 ∂P) / A^3 ≤ A :=
      (div_le_iff₀ (by positivity : 0 < A^3)).mpr (h₄.trans_eq (by ring))
    exact (add_le_add le_rfl hdiv).trans_eq (by unfold A; ring)
  have hLo : anchorScore N t 0 i ≤ X := fun ω =>
    peak_center i n (fun j => anchorScore N t 0 j ω)
  have hHi : X ≤ anchorScore N t 0 i + Z := by
    intro ω
    have h : X ω - anchorScore N t 0 i ω ≤ Z ω :=
      (peak_osc i n (fun j => anchorScore N t 0 j ω)).trans (allowance (U ω) hA)
    exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)
  have hX : Integrable X P := integrable_of_le_of_le (height_meas hn t i n).aestronglyMeasurable
    (ae_of_all _ hLo) (ae_of_all _ hHi) hi (hi.add hz)
  refine ⟨hX,(integral_mono hX (hi.add hz) hHi).trans ?_⟩
  simp only [Pi.add_apply,integral_add hi hz]
  exact add_le_add le_rfl hZ

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss
