/-
Le Chen. T:sh-order. The capped edge count as the boxes increase. Book, Chapters 13 and 20. Adapted
from Cell.FittingEdge and FittingLimit.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

/-- Count the last m marked sites with decision lists entirely in Λ. -/
def fitting (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) : Set ParentHistory :=
  {p | readAncestor u r T p i = 0 ∧ readAncestor u r T p (i+m) ≠ 0 ∧
    ∀ z ∈ readVisits u r T i p, z.1 ∈ Λ}

lemma fitting_meas (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet (fitting u r T m Λ i) := by
  have hm := readAncestor_meas u r T
  have ha (j : ℤ) : MeasurableSet {p | readAncestor u r T p j = 0} :=
    measurableSet_eq_fun hm.eval measurable_const
  suffices h : MeasurableSet {p | ∀ z ∈ readVisits u r T i p, z.1 ∈ Λ} from
    (ha i).inter ((ha (i+m)).compl.inter h)
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hv : Measurable (readVisits u r T i) := measurable_to_countable'
    (readVisits_fiber u r T i)
  exact hv (t:={l | ∀ z ∈ l, z.1 ∈ Λ}) trivial

def fitTotal (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (p : ParentHistory) :=
  ∑ i ∈ Λ, eventUnit (p ∈ fitting u r T m Λ i)

lemma fitTotal_meas (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) :
    Measurable (fitTotal u r T m Λ) :=
  Finset.measurable_fun_sum _ fun _ _ => eventUnit_meas (fitting_meas _ _ _ _ _ _)

lemma fitTotal_card (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (p : ParentHistory) :
    fitTotal u r T m Λ p = ((Λ.filter (fun i => p ∈ fitting u r T m Λ i)).card : ℝ) := by
  simp [fitTotal,eventUnit]

lemma fitting_spec (ho : good O.1.1) (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    O ∈ fitting u r T m Λ i ↔ i ∈ markedEdge (anchorDescendants u r T O.1.1) m ∧
      ∀ z ∈ readVisits u r T i O, z.1 ∈ Λ := by
  simp only [fitting,mem_ofPred_eq,readAncestor_eq (p:=O) ho,markedEdge,anchorDescendants,and_assoc]

lemma fitTotal_bounds (ho : good O.1.1) (hf : (anchorDescendants u r T O.1.1).Finite)
    (hd : OrdConnected (anchorDescendants u r T O.1.1)) (m : ℕ) (Λ : Finset ℤ) :
    fitTotal u r T m Λ O ∈ Icc (0:ℝ) (m:ℝ) := by
  rw [fitTotal_card]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ?_⟩
  let L := Λ.filter (fun i => O ∈ fitting u r T m Λ i)
  have he : (L : Set ℤ) ⊆ markedEdge (anchorDescendants u r T O.1.1) m := fun i hi =>
    ((fitting_spec ho _ _ _ _ _ _).mp (Finset.mem_filter.mp hi).2).1
  have h := Set.ncard_le_ncard he (hf.subset fun _ h => h.1)
  rw [Set.ncard_coe_finset,markedEdge_size hf hd] at h
  exact h.trans (min_le_right _ _)

lemma marked_all_fit (ho : good O.1.1) (hf : (anchorDescendants u r T O.1.1).Finite)
    (hd : OrdConnected (anchorDescendants u r T O.1.1)) (m : ℕ) :
    ∀ᶠ Λ : Finset ℤ in atTop,
      fitTotal u r T m Λ O = ((min (anchorDescendants u r T O.1.1).ncard m : ℕ) : ℝ) := by
  let D := anchorDescendants u r T O.1.1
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

/-- The edge counts are bounded by m and eventually include every
relevant path on each good history with finitely many descendants. -/
lemma fitTotal_limit (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) (m : ℕ) :
    Tendsto (fun Λ => ∫ ω, fitTotal u r T m Λ (parentRecord N B R ω) ∂P) atTop
      (𝓝 (P.real {ω | anchorAncestor u r T (N ω) 0 ≠
        anchorAncestor u r T (N ω) m})) := by
  have hc := (capped h.1 u hrt m).2
  simp only [comp_apply] at hc
  rw [← hc]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (m:ℝ))
  · exact Eventually.of_forall fun _ =>
      ((fitTotal_meas _ _ _ _ _).comp (parentRecord_meas h hr)).aestronglyMeasurable
  · refine Eventually.of_forall fun Λ => ?_
    filter_upwards [(depth_and_good h.1).2,finite_interval h.1 u hrt] with ω ho hd
    have hb := fitTotal_bounds (O:=parentRecord N B R ω) ho hd.1 hd.2 m Λ
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  · exact integrable_const _
  filter_upwards [(depth_and_good h.1).2,finite_interval h.1 u hrt] with ω ho hd
  exact tendsto_const_nhds.congr'
    ((marked_all_fit (O:=parentRecord N B R ω) ho hd.1 hd.2 m).mono fun _ e => e.symm)

lemma fitTotal_int (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) :
    Integrable (fun ω => fitTotal u r T m Λ (parentRecord N B R ω)) P := by
  unfold fitTotal
  exact integrable_finsetSum _ fun i _ =>
    eventUnit_int ((fitting_meas u r T m Λ i).preimage (parentRecord_meas h hr))

end TetrominoDeposition.Sh.Meeting.Box
