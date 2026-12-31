/-
Le Chen. C2 of P:sh-contacts. The finite window of integer prices. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Cell.PriceLattice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma price_mem {L : ℝ} {i : ℤ} (hi : |(i : ℝ)| ≤ 16*(1+L)) :
    i ∈ priceMesh L := by
  have hi' := abs_le.mp (hi.trans (Nat.le_ceil _))
  rw [priceMesh, Finset.mem_Icc]
  exact ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2⟩

/-- A meeting at one of the retained prices. Only the difference needs
to be measurable, since a union bound works with outer probabilities. -/
lemma window_mass {X : Ω → ℝ} {E : Ω → Prop} {L : ℝ}
    (hL : 0 ≤ L) (hi : Integrable X P)
    (hz : ∀ᵐ ω ∂P, ∃ a : ℤ, X ω = (a : ℝ))
    (hX : (∫ ω, |X ω| ∂P) ≤ 2 * L)
    (hm : P.real {ω | ¬ E ω} ≤ 1/4) :
    5/8 ≤ P.real {ω | E ω ∧ ∃ a ∈ (priceMesh L : Set ℤ), X ω = (a : ℝ)} := by
  let B := {ω | 16*(1+L) ≤ |X ω|}
  let A := {ω | E ω ∧ ∃ a ∈ (priceMesh L : Set ℤ), X ω = (a : ℝ)}
  let D := {ω | ¬ E ω}
  have hB : P.real B ≤ 1/8 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 16*(1+L) by positivity)
    exact ((mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi.abs _).trans hX).trans
      (by linarith)
  have hu : P.real (A ∪ (D ∪ B)) = 1 := by
    rw [← probReal_univ (μ := P)]
    apply measureReal_congr
    filter_upwards [hz] with ω hω
    refine iff_of_true ?_ (mem_univ _)
    by_cases he : E ω
    · by_cases hb : ω ∈ B
      · exact Or.inr (Or.inr hb)
      obtain ⟨i,hi'⟩ := hω
      change ¬ 16*(1+L) ≤ |X ω| at hb
      have hv : |X ω| ≤ 16*(1+L) := (lt_of_not_ge hb).le
      rw [hi'] at hv
      exact Or.inl ⟨he,i,price_mem hv,hi'⟩
    exact Or.inr (Or.inl he)
  change P.real D ≤ 1/4 at hm
  change 5/8 ≤ P.real A
  linarith only [hu,hm,hB,measureReal_union_le (μ := P) A (D ∪ B),
    measureReal_union_le (μ := P) D B]

omit [IsProbabilityMeasure P] in
/-- The same finite sum bounds the gain from below and is bounded by
the full price identity. -/
lemma window_bounds {L e A : ℝ} {D : ℤ → ℝ} {E : Set Ω}
    (he : 0 < e) (hE : 5/8 ≤ P.real E)
    (hp : e * (P.real E - 1/8) ≤ ∑' i : (priceMesh L : Set ℤ), D i)
    (hn : ∀ i, 0 ≤ D i) (hs : HasSum D A) :
    e/2 ≤ ∑ i ∈ priceMesh L, D i ∧ (∑ i ∈ priceMesh L, D i) ≤ A := by
  refine ⟨le_trans ?_ (hp.trans_eq (Finset.tsum_subtype' (priceMesh L) D)),
    (hs.summable.sum_le_tsum _ (fun i _ => hn i)).trans_eq hs.tsum_eq⟩
  linarith only [mul_le_mul_of_nonneg_left hE he.le]

end TetrominoDeposition.Sh.Lower
