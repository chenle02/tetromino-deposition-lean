/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.EndLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

variable [IsProbabilityMeasure μ]

lemma le_opposite_speed (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g})
    (side : EndFixed) (u : ℝ) : lineSpeed P N B side u ≤ lineSpeed P N B (opposite side) u := by
  by_contra! he
  let v := lineSpeed P N B side u
  let w := lineSpeed P N B (opposite side) u
  let η := (v-w)/3
  have hv : w < v := he
  have hη : 0 < η := by unfold η; linarith
  have hgap : w+η < v-η := by unfold η; linarith
  obtain ⟨K,hk⟩ := exists_nat_gt (24 * Real.exp 1)
  obtain ⟨A,c,_,hc,hl⟩ := lower_deviation h side u η hη
  obtain ⟨C,d,_,hd,hu⟩ := upper_deviation h hμ (opposite side) u η hη
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((end_decay hc hd A C K hk).eventually (gt_mem_nhds zero_lt_one))).exists
  have ht' : 1 ≤ (m:Time) := by exact_mod_cast hm
  have hr := hl 0 m ht'
  have hg := fun z => hu z m ht'
  simp only [NNReal.coe_natCast] at hr hg
  have h₁ := gap_cover h.1 B side u hgap K m
  exact ht.not_ge (h₁.trans (add_le_add (add_le_add hr (escape_depth h.1 side K m))
    (end_union P N B side u (w+η) C d K m hg)))

lemma speed_common (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g}) (side : EndFixed) :
    lineSpeed P N B side = velocity P N B := by
  cases side
  · rfl
  · exact funext fun u => le_antisymm (le_opposite_speed h hμ .input u)
      (le_opposite_speed h hμ .output u)

end TetrominoDeposition.Cell
