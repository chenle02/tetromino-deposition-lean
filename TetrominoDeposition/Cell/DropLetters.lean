/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainTarget
public import TetrominoDeposition.Cell.LineWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma readRow_le (z : Letter) (h : Profile ℝ) : h ≤ readRow z h := by
  intro i
  unfold readRow
  split
  · split
    · exact le_max_of_le_left (le_add_of_nonneg_right zero_le_one)
    · exact le_add_of_nonneg_right zero_le_one
  · exact le_rfl

lemma mono_row (z : Letter) : Monotone (readRow z) := by
  intro h f g i
  unfold readRow
  split
  · split
    · exact max_le_max (add_le_add (g _) le_rfl) (max_le_max (g _) (g _))
    · exact add_le_add (g _) le_rfl
  · exact g _

lemma subword_row (g : w.Sublist W) (h : Profile ℝ) :
    w.foldr readRow h ≤ W.foldr readRow h := by
  induction g with
  | slnil => exact le_rfl
  | cons z _ ih => exact ih.trans (readRow_le z _)
  | cons_cons z _ ih => exact mono_row z ih

lemma schedule.subword {K : List Key} (hJ : schedule n Λ 0 t J) (hK : schedule n Γ 0 t K)
    (hg : Λ ⊆ Γ) (B : Bits) : (letters B J).Sublist (letters B K) := by
  let f := fun z : Key => decide (z.1 ∈ Λ)
  have hr : schedule n Λ 0 t (K.filter f) := by
    refine ⟨fun z => ?_,hK.2.filter f⟩
    simp only [List.mem_filter,hK.1,f,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hg h.1,h.2⟩,h.1⟩⟩
  rw [hJ.unique hr]
  exact List.filter_sublist.map _

lemma schedule.bounded (hJ : schedule n Λ 0 t J) (hn : good n) (B : Bits) (h : Profile ℝ) :
    (letters B J).foldr readRow h ≤ flow realStep n (marks B) 0 h t := by
  intro i
  obtain ⟨Γ,hΓ,he⟩ := ((eventually_ge_atTop Λ).and
    (eventually_flow hn (s:=0) (t:=t) bot_le i)).exists
  obtain ⟨K,hK,_⟩ := schedule_exists hn.1 0 t Γ
  rw [he B h,← hK.flow_eq hn]
  exact subword_row (hJ.subword hK hΓ B) h i

end Competition

end TetrominoDeposition.Cell
