/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.StickyTree
public import TetrominoDeposition.Cell.WordArrivalLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

omit [MeasurableSpace Ω] in
lemma layer_sum (N : Ω → Counts) (B : Ω → Bits) (s t : Time) (y : ℤ) (k : ℕ)
    {ω : Ω} (hr : regular (N ω)) :
    (stickyCount (N ω) (B ω) s t y k:ℝ) =
      ∑ l ∈ moveWords k, (finished N B s t y k l).indicator (fun _ => (1:ℝ)) ω := by
  classical
  let ok := fun l => ω ∈ finished N B s t y k l
  have he : {l ∈ (moveWords k : Set _) | wordValue y l ∈ stickyPaths (N ω) (B ω) s t y} =
      ((moveWords k).filter ok : Set _) := by
    ext l
    rw [Finset.mem_coe,Finset.mem_filter]
    exact and_congr_right fun hl => word_in_sticky hr (B ω) hl y s t
  unfold stickyCount
  rw [sticky_layer,he,ncard_image_of_injective _ (wordValue_injective y),ncard_coe_finset]
  simp only [Set.indicator,Finset.sum_boole,ok]

lemma mean_finished (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) (k : ℕ) :
    let C := fun ω => (stickyCount (N ω) (B ω) s t y k:ℝ)
    let r := fraction α*(t-s)
    Integrable C P ∧ (∫ ω, C ω ∂P) = 3^k * (poissonMeasure r).real {k} := by
  intro C r
  let g l := (finished N B s t y k l).indicator (fun _ => (1:ℝ))
  have he : C =ᵐ[P] fun ω => ∑ l ∈ moveWords k, g l ω :=
    (regular_ae h.1).mono fun _ hr => layer_sum N B s t y k hr
  have hi (l) (_ : l ∈ moveWords k) : Integrable (g l) P :=
    (integrable_const _).indicator (finished_meas h _ _ _ _ _)
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  have hg (l) : (∫ ω, g l ω ∂P) = (poissonMeasure r).real {k} :=
    (integral_indicator_one (μ:=P) (finished_meas h s t y k l)).trans (finished_mass h hst y k l)
  simp only [hg,Finset.sum_const,moveWords_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end TetrominoDeposition.Cell
