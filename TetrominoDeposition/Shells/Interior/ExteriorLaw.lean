/-
Le Chen. Group two outside observations against a fresh middle slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (ClockLaw Region)

variable {μ : Measure AxisZ} {a b c d : ℝ} {A B E : Set AxisZ}

lemma LocalSet.indicator (h : LocalSet a b A) :
    (Region.mk a b univ).Local (A.indicator (1 : AxisZ → ℝ)) := by
  intro X Y hX hY hs
  have he : (X ∈ A) = (Y ∈ A) := h.2 X Y hX hY hs
  by_cases hx : X ∈ A
  · rw [indicator_of_mem hx,indicator_of_mem (he ▸ hx)]; rfl
  · have hy : Y ∉ A := fun hy => hx (he.symm ▸ hy)
    rw [indicator_of_notMem hx,indicator_of_notMem hy]

lemma exterior_law (h : ClockLaw μ) (ha : a < b) (hb : b < c) (hc : c < d)
    (hA : LocalSet a b A) (hB : LocalSet c d B) (hE : LocalSet b c E) :
    μ (A ∩ B ∩ E) = μ (A ∩ B) * μ E := by
  let D : Fin 3 → Region := ![⟨a,b,univ⟩,⟨b,c,univ⟩,⟨c,d,univ⟩]
  let J : Fin 3 → Set AxisZ := ![A,E,B]
  let f (i : Fin 3) := (J i).indicator (1 : AxisZ → ℝ)
  have hm (i) : Measurable (f i) := by
    refine measurable_const.indicator ?_
    fin_cases i
    · exact hA.1
    · exact hE.1
    · exact hB.1
  have hi : iIndepFun f μ := by
    refine h.separate _ D ?_ ?_ f hm ?_
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [D,Region.apart,hb.le] at *
    · intro i
      fin_cases i
      · exact hA.indicator
      · exact hE.indicator
      · exact hB.indicator
  have hw := (hi.indepFun_prodMk hm 0 2 1 (by decide) (by decide)).measure_inter_preimage_eq_mul
    ({1} ×ˢ {1}) {1} ((measurableSet_singleton _).prod (measurableSet_singleton _))
    (measurableSet_singleton _)
  have he (i : Fin 3) : f i ⁻¹' {1} = J i := by
    ext X
    exact Set.indicator_eq_one_iff_mem ℝ
  have hp : (fun X => (f 0 X,f 2 X)) ⁻¹' ({1} ×ˢ {1}) =
      (f 0 ⁻¹' {1}) ∩ (f 2 ⁻¹' {1}) := rfl
  rw [hp,he,he,he] at hw
  exact hw

end TetrominoDeposition.Shells.Interior
