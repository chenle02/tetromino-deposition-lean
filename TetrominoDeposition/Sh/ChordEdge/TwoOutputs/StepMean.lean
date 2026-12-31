/- Le Chen. P:sh-chord B4. Mean loss of the selected route at one output. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.StepChoice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

namespace Step

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} {s r M v ε : ℝ}
    {χ : Catalogue → ℤ × ℤ}

/-- The candidate on the original sample space. -/
def value (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks)
    (χ : Catalogue → ℤ × ℤ) (s r : ℝ) (i : ℤ) : Ω → ℝ :=
  candidate χ (chordTime μ s) (chordTime μ r) i ∘
    cutPair (chordTime μ s) ∘ recordOf N B

lemma comparison (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (hs : 0 ≤ s) (hr : 0 < r) (hw : NearAt μ P N B v M r ε χ) (i : ℤ) :
    Integrable (value μ N B χ s r i) P ∧
    value μ N B χ s r i ≤ᵐ[P] chordScore μ N B (s+r) 0 i := by
  let a := chordTime μ s
  let t := chordTime μ r
  let R := reward χ t i ∘ resumeAt a ∘ recordOf N B
  let F := chordScore μ N B (s+r) 0 i
  let V := value μ N B χ s r i
  have ha : chordTime μ (s+r) = a+t := by
    unfold a t chordTime
    rw [add_div,Real.toNNReal_add (div_nonneg hs hμ.le) (div_nonneg hr.le hμ.le)]
  have h : ∀ᵐ ω ∂P, R ω ≤ V ω ∧ V ω ≤ F ω := by
    filter_upwards [search_event hc.1,valid_ae hc hw a i] with ω hn hv
    simp only [F,chordScore,ha]
    exact bounds (χ := χ) (t := t) (i := i) hn.1 hn.2 hv
  have hR : Integrable R P :=
    ((cut_inputs hc a).2.comp (reward_meas hw.1 t i)).integrable_iff.mpr (hw.2 i).2.1
  have hF : Integrable F P := age_int hc _ _
  have hm : Measurable V :=
    (candidate_meas hw.1 a t i).comp ((cutPair_meas a).comp (record_meas hc))
  refine ⟨(hF.abs.add hR.abs).mono' hm.aestronglyMeasurable ?_,h.mono fun _ hw => hw.2⟩
  filter_upwards [h] with ω hω
  change ‖V ω‖ ≤ |F ω| + |R ω|
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hω.1,hω.2,le_abs_self (F ω),neg_le_abs (R ω),
    abs_nonneg (F ω),abs_nonneg (R ω)]

lemma section_eq (hc : Inputs μ P N B) (s r : ℝ) (i : ℤ) (χ : Catalogue → ℤ × ℤ)
    (ω : Ω) :
    (∫ ξ, candidate χ (chordTime μ s) (chordTime μ r) i
      (atCut (chordTime μ s) (recordOf N B ξ),recordOf N B ω) ∂P) =
      avg μ P N B s + prize μ N B χ r i ω := by
  let z := i + offset μ N B χ r i ω
  calc
    _ = ∫ ξ, chordScore μ N B s 0 z ξ + prize μ N B χ r i ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [search_event hc.1] with ξ hξ
      simp only [candidate,recordOf,Trial.flat_past hξ.1 hξ.2,chordScore,scoreFromZero,
        z,offset,prize,reward,choice,readChoice]
    _ = _ := by
      rw [integral_add (age_int hc s z) (integrable_const _),integral_const,probReal_univ,
        one_smul,age_same hc s z]

/-- Conditional on the entire fresh record, the older contribution
has the same mean at every possible input. -/
lemma mean (hc : Inputs μ P N B) (hw : NearAt μ P N B v M r ε χ) (i : ℤ)
    (hi : Integrable (value μ N B χ s r i) P) :
    avg μ P N B s + (r*v - ε*M) ≤ ∫ ω, value μ N B χ s r i ω ∂P := by
  let a := chordTime μ s
  let t := chordTime μ r
  let f := candidate χ a t i ∘ Prod.map (atCut a ∘ recordOf N B) (recordOf N B)
  have hl := (Trial.law hc a).comp (candidate_meas hw.1 a t i)
  have hf : Integrable f (P.prod P) := hl.integrable_iff.mp hi
  have he : (∫ ω, value μ N B χ s r i ω ∂P) = ∫ w, f w ∂P.prod P := hl.integral_eq
  have hp : Integrable (prize μ N B χ r i) P := (hw.2 i).2.1
  have hb : r*v - (∫ ω, prize μ N B χ r i ω ∂P) ≤ ε*M := (hw.2 i).2.2.2.2.2.1.2
  rw [he,integral_prod_symm _ hf]
  calc
    _ ≤ ∫ ω, avg μ P N B s + prize μ N B χ r i ω ∂P := by
      rw [integral_add (integrable_const _) hp,integral_const,probReal_univ,one_smul]
      linarith only [hb]
    _ = _ := integral_congr_ae (.of_forall fun ω => (section_eq hc s r i χ ω).symm)

end Step

theorem drift_nonneg {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    {B : Ω → Marks} {s r M v ε : ℝ} {χ : Catalogue → ℤ × ℤ}
    (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : 0 ≤ s) (hr : 0 < r)
    (hw : NearAt μ P N B v M r ε χ) :
    r*v - ε*M ≤ avg μ P N B (s+r) - avg μ P N B s := by
  obtain ⟨hi,hb⟩ := Step.comparison hμ hc hs hr hw 0
  have h := (Step.mean hc hw 0 hi).trans (integral_mono_ae hi (age_int hc _ _) hb)
  exact le_sub_iff_add_le'.mpr h

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
