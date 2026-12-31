/-
Le Chen. B09 dyadic cell full-duration penalty tests: measurable flow proxies with slope 1/(2
Bf(L)), equivalence with weightsAt bounds on good records, and probability lower bounds on
translated windows (s0, s0 + L]. Uses IntervalPenalty from FixedTailBounds.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCutPos
public import TetrominoDeposition.Cell.PhysicalScaleRatioLength
public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyOne
public import TetrominoDeposition.Cell.PhysicalScaleRatioShiftReal
public import TetrominoDeposition.Cell.PhysicalScaleRatioProxy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

open PhysicalScaleRatio

lemma measurableSet_const_imp {Ω : Type*} [MeasurableSpace Ω] {p : Prop} {S : Set Ω}
    (hS : MeasurableSet S) : MeasurableSet {ω : Ω | p → ω ∈ S} := by
  by_cases hp : p
  · have heq : {ω : Ω | p → ω ∈ S} = S := by
      ext ω
      exact ⟨fun h => h hp, fun h _ => h⟩
    rw [heq]
    exact hS
  · have heq : {ω : Ω | p → ω ∈ S} = Set.univ := by
      ext ω
      constructor
      · intro h; exact Set.mem_univ ω
      · intro h hcontra; exact absurd hcontra hp
    rw [heq]
    exact MeasurableSet.univ

/-- Full-duration penalized reward bound on window (s, t'): all inputs x,
outputs y within Bs² of centre z, and realized weights q on (s, t']. -/
def penWinPred (n : Counts) (b : Marks) (v0 Bs pen : ℝ) (s t' : Time) (z : ℝ) : Prop :=
  ∀ x y q : ℤ, |(y : ℝ) - z| ≤ Bs ^ 2 →
    q ∈ weightsAt n b s t' x y →
    (q : ℝ) - ((t' : ℝ) - (s : ℝ)) * v0 + |(x : ℝ) - (y : ℝ)| / (2 * Bs) ≤ pen * Bs

/-- Measurable flow-proxy good set on records for window (s, t'). -/
def penGoodRec (v0 Bs pen z : ℝ) (s t' : Time) : Set (Counts × Marks) :=
  ⋂ (y : ℤ), {r : Counts × Marks |
    |(y : ℝ) - z| ≤ Bs ^ 2 →
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((x : ℝ) - y)) t' y ≤
          ((t' : ℝ) - (s : ℝ)) * v0 + pen * Bs ∧
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((y : ℝ) - (x : ℝ))) t' y ≤
          ((t' : ℝ) - (s : ℝ)) * v0 + pen * Bs}

lemma measurableSet_penGoodRec (v0 Bs pen z : ℝ) (s t' : Time) :
    MeasurableSet (penGoodRec v0 Bs pen z s t') := by
  apply MeasurableSet.iInter
  intro y
  have hm1 : Measurable (fun r : Counts × Marks =>
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((x : ℝ) - y)) t' y) :=
    measurable_flow_on_record s t' _ y
  have hm2 : Measurable (fun r : Counts × Marks =>
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((y : ℝ) - (x : ℝ))) t' y) :=
    measurable_flow_on_record s t' _ y
  have hQ : MeasurableSet {r : Counts × Marks |
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((x : ℝ) - y)) t' y ≤
          ((t' : ℝ) - (s : ℝ)) * v0 + pen * Bs ∧
      flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((y : ℝ) - (x : ℝ))) t' y ≤
          ((t' : ℝ) - (s : ℝ)) * v0 + pen * Bs} :=
    (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  have hgen := measurableSet_const_imp (p := |(y : ℝ) - z| ≤ Bs ^ 2) hQ
  exact hgen

lemma penGoodRec_mem_iff {n : Counts} {b : Marks} {v0 Bs pen : ℝ} {s t' : Time} {z : ℝ}
    (hn : good n) (hBs : 0 < Bs) :
    ((n, b) : Counts × Marks) ∈ penGoodRec v0 Bs pen z s t' ↔
      penWinPred n b v0 Bs pen s t' z := by
  have hu0 : (0 : ℝ) ≤ 1 / (2 * Bs) := by positivity
  unfold penGoodRec penWinPred
  constructor
  · intro h x y q hy hq
    have hyin := Set.mem_iInter.mp h y
    simp only [Set.mem_ofPred_eq] at hyin
    have hflows := hyin hy
    have habs := (abs_linear_flow_iff (y := y) (u := 1 / (2 * Bs)) hn hu0).mpr hflows
    have hbound := habs x q hq
    have heq1 : (1 / (2 * Bs)) * |(x : ℝ) - (y : ℝ)| = |(x : ℝ) - (y : ℝ)| / (2 * Bs) := by
      ring
    rw [heq1] at hbound
    linarith
  · intro h
    apply Set.mem_iInter.mpr
    intro y
    simp only [Set.mem_ofPred_eq]
    intro hy
    apply (abs_linear_flow_iff (y := y) (u := 1 / (2 * Bs)) hn hu0).mp
    intro x q hq
    have hbound := h x y q hy hq
    have heq1 : (1 / (2 * Bs)) * |(x : ℝ) - (y : ℝ)| = |(x : ℝ) - (y : ℝ)| / (2 * Bs) := by
      ring
    rw [heq1]
    linarith

/-- Probability lower bound for the flow-proxy cell event on translated window
(s0, s0 + L], from IntervalPenalty at duration L with scale Bf (L:ℝ). -/
lemma cellFlowGood_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0r : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ}
    (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (s0 L : Time) {pen z : ℝ} (hBpos : 0 < Bf (L : ℝ))
    (ht : t₀ ≤ (L : ℝ)) (hpen : 1 ≤ pen) :
    1 - C * Real.exp (-(c * pen)) ≤ P.real ((preResume N M s0) ⁻¹' (penGoodRec v0r (Bf (L : ℝ)) pen z 0 L)) := by
  have hSmeas : MeasurableSet (penGoodRec v0r (Bf (L : ℝ)) pen z 0 L) :=
    measurableSet_penGoodRec _ _ _ _ _ _
  have hEmeas : MeasurableSet ((preResume N M s0) ⁻¹' (penGoodRec v0r (Bf (L : ℝ)) pen z 0 L)) :=
    hSmeas.preimage (measurable_preResume hM s0)
  have hshiftC := shift_pre_real_eq hM s0 hSmeas.compl
    (E := (((preResume N M s0) ⁻¹' (penGoodRec v0r (Bf (L : ℝ)) pen z 0 L)))ᶜ) (by filter_upwards [] with ω; exact Iff.rfl)
  have hnull : P.real {ω : Ω | ¬ good (N ω)} = 0 := real_not_good_eq_zero hM
  have hsub : ((fun ω : Ω => (N ω, marks (M ω))) ⁻¹' ((penGoodRec v0r (Bf (L : ℝ)) pen z 0 L))ᶜ) ⊆
      intervalEvent N M v0r Bf L z pen ∪ {ω : Ω | ¬ good (N ω)} := by
    intro ω hω
    by_cases hg : good (N ω)
    · apply Or.inl
      by_contra hnoInt
      have hno : ω ∉ intervalEvent N M v0r Bf L z pen := hnoInt
      have hmemC : (N ω, marks (M ω)) ∈ ((penGoodRec v0r (Bf (L : ℝ)) pen z 0 L))ᶜ := by
        exact hω
      have hnotpen : ¬ penWinPred (N ω) (marks (M ω)) v0r (Bf (L : ℝ)) pen (0 : Time) L z :=
        fun hp => hmemC ((penGoodRec_mem_iff (v0 := v0r) (Bs := Bf (L : ℝ))
          (pen := pen) (s := (0 : Time)) (t' := L) (z := z) hg hBpos).mpr hp)
      apply hnotpen
      intro x y q hy hq
      exact intervalEvent_outside_bound (r := (0 : Time)) (t := L) hno bot_le hy hq
    · exact Or.inr hg
  have h1 : P.real ((fun ω : Ω => (N ω, marks (M ω))) ⁻¹' ((penGoodRec v0r (Bf (L : ℝ)) pen z 0 L))ᶜ) ≤
      P.real (intervalEvent N M v0r Bf L z pen ∪ {ω : Ω | ¬ good (N ω)}) :=
    measureReal_mono (μ := P) hsub
  rw [← hshiftC] at h1
  have hU := measureReal_union_le (μ := P)
    (intervalEvent N M v0r Bf L z pen) {ω : Ω | ¬ good (N ω)}
  have hIpB := hIP L ht z pen hpen
  have hsum := measureReal_add_measureReal_compl (μ := P) hEmeas
  have hu1 : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [hu1] at hsum
  linarith

end PhysicalModulus

end TetrominoDeposition.Cell
