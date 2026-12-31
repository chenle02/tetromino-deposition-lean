/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Profile ℝ} {K : ℕ → ℝ} {p : ℕ}

lemma difference_ae (h : SpatialMoments P X K) (x y : ℤ) :
    AEMeasurable (fun ω => X ω x - X ω y) P := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have hm := (h 4 le_rfl x (y-x).toNat (by omega)).1
    rw [show x + ((y-x).toNat : ℤ) = y by omega] at hm
    simpa only [neg_sub] using (show AEMeasurable (fun ω => -(X ω y - X ω x)) P from hm.neg)
  · subst x
    simp only [sub_self]
    exact aemeasurable_const
  · have hm := (h 4 le_rfl y (x-y).toNat (by omega)).1
    rw [show y + ((x-y).toNat : ℤ) = x by omega] at hm
    exact hm

lemma osc_ae (h : SpatialMoments P X K) (n : ℕ) (y : ℤ) :
    AEMeasurable (fun ω => oscillation n y (X ω)) P := by
  have hn : (radius n).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hm : Measurable (fun f : ℤ → ℝ => (radius n).sup' hn fun i => |f i|) := by
    have hh := Finset.measurable_sup' hn
      (f := fun i (f : ℤ → ℝ) => |f i|) (fun i _ => by fun_prop)
    convert hh using 1
    funext f
    exact (Finset.sup'_apply hn (fun i (g : ℤ → ℝ) => |g i|) f).symm
  exact hm.comp_aemeasurable (AEMeasurable.of_eval
    (f := fun ω (i : ℤ) => X ω (y+i) - X ω y) fun _ => difference_ae h _ _)

end SpatialOscillation

end TetrominoDeposition.Cell
