/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {g : Mark} {j : ℤ}

lemma real_row (hj : j ∈ footprint g) (v : Profile ℝ) :
    IsGreatest ((fun c => v c + (weight g j c : ℝ)) '' (readers g : Set ℤ))
      (realStep g j v) := by
  have hs : (readers g : Set ℤ).Nonempty := ⟨j,(step_bounds _ _ hj).1⟩
  exact (hs.image _).isGreatest_csSup ((readers g).finite_toSet.image _)

lemma reads_real : Reads realStep := by
  intro g j hj v v' h
  unfold realStep
  congr 1
  exact image_congr fun c hc => by rw [h c hc]

lemma real_row_meas (hj : j ∈ footprint g) : Measurable (realStep g j) := by
  apply measurable_of_Iic
  intro a
  have eq : realStep g j ⁻¹' Iic a =
      {v | ∀ c : ℤ, c ∈ readers g → v c + (weight g j c : ℝ) ≤ a} := by
    ext v
    constructor
    · exact fun h c hc => le_trans ((real_row hj v).2 (mem_image_of_mem _ hc)) h
    · intro h
      obtain ⟨c,hc,he⟩ := (real_row hj v).1
      exact he.ge.trans (h c hc)
  rw [eq]
  exact test_forall fun c => test_imp (test_const _) (measurableSet_le
    ((measurable_pi_apply c).add measurable_const) measurable_const)

lemma step_measurable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Mark}
    {V : Ω → Profile ℝ} {D : Ω → ℝ} (hg : Measurable G)
    (hv : Measurable V) (hd : Measurable D) (j : ℤ) :
    Measurable (fun ω => applyMark realStep (G ω) j (V ω) (D ω)) := by
  let f := fun ω g => applyMark realStep g j (V ω) (D ω)
  have eq : (fun ω => applyMark realStep (G ω) j (V ω) (D ω)) =
      fun ω => pick (fun g => G ω = g) (f ω) (D ω) := by
    funext ω
    exact (pick_eq (f ω) (D ω) (show uniqueAt (fun g => G ω = g) (G ω) from
      ⟨rfl,fun _ h => h.symm⟩)).symm
  rw [eq]
  refine measurable_pick (fun g => hg (measurableSet_singleton g)) ?_ hd
  intro g
  unfold f applyMark
  by_cases hj : j ∈ footprint g
  · simp only [ite_eq_left hj]
    exact (real_row_meas hj).comp hv
  · simpa only [ite_eq_right hj] using hd

end TetrominoDeposition.Cell
