/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.FittingEdge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

open scoped Topology

lemma marked_all_fit (ho : good O.1.1) (hf : (descendants u r T O).Finite)
    (hd : OrdConnected (descendants u r T O)) (m : ℕ) :
    ∀ᶠ Λ : Finset ℤ in atTop,
      fitTotal u r T m Λ O = ((min (descendants u r T O).ncard m : ℕ) : ℝ) := by
  let D := descendants u r T O
  let F := markedEdge D m
  have hF : F.Finite := hf.subset fun _ h => h.1
  let J := hF.toFinset
  let L := J.biUnion fun i => (readVisits u r T i O).toFinset.image Prod.fst
  filter_upwards [eventually_ge_atTop (J ∪ L)] with Λ hΛ
  have he : Λ.filter (fun i => O ∈ fitting u r T m Λ i) = J := by
    ext i
    rw [Finset.mem_filter,fitting_spec ho]
    constructor
    · intro h
      exact hF.mem_toFinset.mpr h.2.1
    intro h
    refine ⟨hΛ (Finset.mem_union_left _ h),hF.mem_toFinset.mp h,?_⟩
    intro z hz
    exact hΛ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,h,Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.mpr hz)⟩))
  rw [fitTotal_card,he,← markedEdge_size hf hd]
  have ha : J.card = F.ncard := by
    rw [← Set.ncard_coe_finset,show (J : Set ℤ) = F from hF.coe_toFinset]
  exact congrArg Nat.cast ha

lemma fitTotal_limit (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (m : ℕ) :
    Tendsto (fun Λ => ∫ ω, fitTotal u r T m Λ (parentRecord N B R ω) ∂P) atTop
      (𝓝 (P.real {ω | ancestor u r T (parentRecord N B R ω) 0 ≠
        ancestor u r T (parentRecord N B R ω) m})) := by
  rw [← (separation_mean h hr u r T m).2]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (m:ℝ))
  · exact Eventually.of_forall fun _ =>
      ((fitTotal_meas _ _ _ _ _).comp (parentRecord_meas h hr)).aestronglyMeasurable
  · refine Eventually.of_forall fun Λ => ?_
    filter_upwards [(depth_and_good h.1).2,descendants_finite h hr u r T] with ω ho hd
    have hb := fitTotal_bounds (O:=parentRecord N B R ω) ho hd.1 hd.2 m Λ
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  · exact integrable_const _
  filter_upwards [(depth_and_good h.1).2,descendants_finite h hr u r T] with ω ho hd
  exact tendsto_const_nhds.congr' ((marked_all_fit (O:=parentRecord N B R ω) ho hd.1 hd.2 m).mono fun _ e => e.symm)

end TetrominoDeposition.Cell
