/-
Le Chen. A common quantile bound from a lower bound and an upper mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyQuantileLeast

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p r u δ B : ℝ}

lemma bounded_threshold {P : Measure Ω} [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hi : Integrable Y P) (hl : ∀ᵐ ω ∂P, -B ≤ Y ω)
    (hm : (∫ ω, Y ω ∂P) ≤ B) (hb : 0 ≤ B) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let A := {x : ℝ | P.real {ω | x < Y ω} ≤ δ}
    IsLeast A (sInf A) ∧ |sInf A| ≤ max B ((2*B+1)/δ) := by
  intro A
  have hlow : -B ∈ lowerBounds A := by
    intro x hx
    by_contra! h
    have hfull : {ω | x < Y ω} =ᵐ[P] univ := by
      filter_upwards [hl] with ω hw
      exact ⟨fun _ => mem_univ _, fun _ => lt_of_lt_of_le h hw⟩
    have he : P.real {ω | x < Y ω} = 1 := (measureReal_congr hfull).trans probReal_univ
    exact hδ.2.not_ge (he ▸ (show P.real {ω | x < Y ω} ≤ δ from hx))
  let L := (2*B+1)/δ
  have hd := hδ.1
  have hL : 0 < L := by unfold L; positivity
  have htop : L ∈ A := by
    have hi' : Integrable (fun ω => Y ω + B) P := hi.add (integrable_const B)
    have hn : ∀ᵐ ω ∂P, 0 ≤ Y ω + B := hl.mono fun _ hw => by linarith
    have hmark := mul_meas_ge_le_integral_of_nonneg hn hi' L
    rw [integral_add hi (integrable_const B), integral_const, probReal_univ, one_smul] at hmark
    change P.real {ω | L < Y ω} ≤ δ
    apply le_of_mul_le_mul_left _ hL
    have he : L * δ = 2*B+1 := div_mul_cancel₀ _ hd.ne'
    rw [he]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hL.le).trans
      (hmark.trans (by linarith))
    intro ω hw
    exact le_trans (le_of_lt (show L < Y ω from hw)) (le_add_of_nonneg_right hb)
  have h := least_threshold Y δ ⟨_,hlow⟩ ⟨L,htop⟩
  exact ⟨h, abs_le.mpr ⟨(neg_le_neg (le_max_left B L)).trans (hlow h.1),
    (h.2 htop).trans (le_max_right B L)⟩⟩

end TetrominoDeposition.Ages.ScoreSupply
