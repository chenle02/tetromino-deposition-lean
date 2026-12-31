/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma strip_sep (h : o < p) (i j : Fin W) :
    o*(W:ℤ)+i.val < p*(W:ℤ)+j.val := by
  have h₁ := mul_le_mul_of_nonneg_right (show o+1 ≤ p by omega)
    (show 0 ≤ (W:ℤ) by omega)
  rw [add_mul,one_mul] at h₁
  omega

lemma strip_inj (W : ℕ) : Injective
    (fun p : Σ _ : ℤ, Fin W => p.1*(W:ℤ)+p.2.val) := by
  rintro ⟨o,i⟩ ⟨p,j⟩ (he : o*(W:ℤ)+i.val = p*(W:ℤ)+j.val)
  rcases lt_trichotomy o p with h | h | h
  · exact ((strip_sep h i j).ne he).elim
  · subst p
    rw [show i = j by apply Fin.ext; omega]
  exact ((strip_sep h j i).ne he.symm).elim

lemma strips_indep (hc : MarkedClocks α P N M) (W : ℕ)
    {H : Catalogue → Catalogue}
    (hh : MeasurePreserving H (P.map fun ω => (N ω,marks (M ω)))
      (P.map fun ω => (N ω,marks (M ω)))) :
    iIndepFun (fun i ω => stripRows W i (H (N ω,marks (M ω)))) P := by
  let D := fun ω => (N ω,marks (M ω))
  have hm : Measurable D := record_meas (cell_inputs hc)
  have hd : IdentDistrib D (H ∘ D) P P := by
    refine ⟨hm.aemeasurable,(hh.measurable.comp hm).aemeasurable,?_⟩
    rw [← Measure.map_map hh.measurable hm]
    exact hh.map_eq.symm
  have hi := carry_independence hm (hh.measurable.comp hm) hd wholeRow whole_meas
    (whole_indep hc)
  exact regroup (B := fun ω a => wholeRow a (H (D ω)))
    (Measurable.of_eval fun a => (whole_meas a).comp (hh.measurable.comp hm))
    hi (K := fun _ : ℤ => Fin W) (fun a j => a*(W:ℤ)+j.val) (strip_inj W)

end Chord

end TetrominoDeposition.Cell
