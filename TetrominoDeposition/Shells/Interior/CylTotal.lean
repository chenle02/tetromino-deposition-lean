/-
Le Chen. Summing failures over the pieces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylChance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {n m : ℕ} {a T y W w b l h H β ξ δ : ℝ} {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}

lemma cyl_total (hl : 0 < l) (hn : n*l = T) (hn' : 0 < n)
    (hb : 2*l < β*T) (hh : h ≤ H) (hξ : ξ/4 + n*(3*δ) ≤ ξ)
    (hu : D.law.real {ω | ¬ ∀ i : Fin n,
      ExitPiece (edge a l i) l y W w (D.read ω)} ≤ ξ/4)
    (hv : ∀ i : Fin n, D.law.real {ω |
      SliceFail a T y W w b (edge a l i) l h e r (D.read ω)} ≤ 3*δ) :
    D.law.real {ω | Fail a T y W w b H (β*T) e r (D.read ω)} ≤ ξ := by
  let A := {ω | ¬ ∀ i : Fin n, ExitPiece (edge a l i) l y W w (D.read ω)}
  let B := fun i : Fin n => {ω | SliceFail a T y W w b (edge a l i) l h e r (D.read ω)}
  have hB : D.law.real (⋃ i, B i) ≤ n*(3*δ) := by
    refine (measureReal_iUnion_fintype_le B).trans
      ((Finset.sum_le_sum (fun i _ => hv i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hz := (measureReal_union_le A (⋃ i, B i) (μ := D.law)).trans
    ((add_le_add hu hB).trans hξ)
  refine le_trans ?_ hz
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hf
  by_cases ha : ω ∈ A
  · exact .inl ha
  right
  by_contra hm
  refine cyl_together (D.cut _ hω.1) hl hn hn' hb hh ?_ hf
  intro i
  by_contra hi
  exact hm (mem_iUnion.mpr ⟨i,(not_not.mp ha) i,hi⟩)

end TetrominoDeposition.Shells.Interior
