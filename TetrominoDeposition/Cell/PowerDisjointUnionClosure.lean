/-
Closure of `PowerDisjointUnion` (disjoint occurrence for a union of windows): for finite
subfamilies, a common endpoint-aligned grid bounds the disjoint certificate event at each mesh
level by `certificateComparison`; outer measure of increasing measurable approximants gives
the limit. Countable families are then exhausted by their finite subsets via
`Directed.measure_iUnion` (which holds for non-measurable sets on countable index types).
Target `PowerDisjointUnionTarget.lean` is untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointUnionFinite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace UGrid

open DisjCert

/-- Outer-measure limit bound for eventually-increasing measurable approximants
(same argument as `DisjCert.outer_le_of_eventually`). -/
lemma outer_le_of_eventually {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (D : ℕ → Set Ω) (B : ℝ≥0∞)
    (hDmeas : ∀ m, MeasurableSet (D m))
    (hbound : ∀ m, P (D m) ≤ B)
    (hE : E ⊆ {ω | ∀ᶠ m in atTop, ω ∈ D m}) :
    P E ≤ B := by
  let K (j : ℕ) : Set Ω := ⋂ m ≥ j, D m
  have hKmeas : ∀ j, MeasurableSet (K j) :=
    fun j => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hDmeas m
  have hKmono : Monotone K := by
    intro j l h ω hω
    exact mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hω m (h.trans hm)
  have hKB : ∀ j, P (K j) ≤ B := by
    intro j
    exact (measure_mono (fun _ hω => mem_iInter₂.mp hω (j + 1) (Nat.le_succ j))).trans (hbound (j + 1))
  have hU : P (⋃ j, K j) ≤ B := by
    rw [hKmono.measure_iUnion]
    exact iSup_le hKB
  have heq : {ω | ∀ᶠ m in atTop, ω ∈ D m} = ⋃ j, K j := by
    ext ω
    constructor
    · intro hω
      obtain ⟨a, ha⟩ := eventually_atTop.mp hω
      exact Set.mem_iUnion.mpr ⟨a, mem_iInter₂.mpr fun m hm => ha m hm⟩
    · intro hω
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
      exact eventually_atTop.mpr ⟨j, fun m hm => mem_iInter₂.mp hj m hm⟩
  rw [heq] at hE
  exact (measure_mono hE).trans hU

/-- Finite-subfamily bound on one common endpoint-aligned grid. -/
lemma finite_family_bound {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hc : MarkedClocks α P N B) (F₁ F₂ : Finset WinSpec) :
    P {ω : Ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
        (∃ w ∈ (↑F₁ : Set WinSpec), WinCert (N ω) (B ω) w S₁) ∧
        (∃ w ∈ (↑F₂ : Set WinSpec), WinCert (N ω) (B ω) w S₂)} ≤
      P {ω : Ω | ∃ w ∈ (↑F₁ : Set WinSpec), w.z ≤ WinScore (N ω) (B ω) w} *
      P {ω : Ω | ∃ w ∈ (↑F₂ : Set WinSpec), w.z ≤ WinScore (N ω) (B ω) w} := by
  classical
  let U : Finset WinSpec := F₁ ∪ F₂
  let E : Finset Time := U.biUnion (fun w => {w.s, w.t})
  let T : Time := U.sup (fun w => w.t)
  have hF1U : ∀ w ∈ F₁, w ∈ U := fun w hw => Finset.mem_union_left _ hw
  have hF2U : ∀ w ∈ F₂, w ∈ U := fun w hw => Finset.mem_union_right _ hw
  have hT : ∀ v ∈ E, v ≤ T := by
    intro v hv
    obtain ⟨w, hwU, hvw⟩ := Finset.mem_biUnion.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvw
    have hwtT : w.t ≤ T := Finset.le_sup (f := fun x : WinSpec => x.t) hwU
    rcases hvw with rfl | rfl
    · exact w.hs.trans hwtT
    · exact hwtT
  have hsE : ∀ w ∈ U, w.s ∈ endPts E T := by
    intro w hwU
    have hmem : w.s ∈ E := Finset.mem_biUnion.mpr ⟨w, hwU, by simp⟩
    simp [endPts, hmem]
  have htE : ∀ w ∈ U, w.t ∈ endPts E T := by
    intro w hwU
    have hmem : w.t ∈ E := Finset.mem_biUnion.mpr ⟨w, hwU, by simp⟩
    simp [endPts, hmem]
  let Lset : Set Ω := {ω : Ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      (∃ w ∈ (↑F₁ : Set WinSpec), WinCert (N ω) (B ω) w S₁) ∧
      (∃ w ∈ (↑F₂ : Set WinSpec), WinCert (N ω) (B ω) w S₂)}
  let D : ℕ → Set Ω := fun k =>
    gSample E T k N B ⁻¹' joint E T k (↑F₁) (↑F₂)
  have hDmeas : ∀ m, MeasurableSet (D m) := fun m =>
    (gSample_meas hc E T m) (to_countable _).measurableSet
  have hbound : ∀ m, P (D m) ≤
      P {ω : Ω | ∃ w ∈ (↑F₁ : Set WinSpec), w.z ≤ WinScore (N ω) (B ω) w} *
      P {ω : Ω | ∃ w ∈ (↑F₂ : Set WinSpec), w.z ≤ WinScore (N ω) (B ω) w} :=
    fun m => finite_bound hc E T m (↑F₁) (↑F₂)
  have hN₀ : P {ω : Ω | ¬ good (N ω)} = 0 := ae_iff.mp (depth_and_good hc.1).2
  have hsub : Lset ⊆ {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ {ω : Ω | ¬ good (N ω)} := by
    intro ω hω
    by_cases hn : good (N ω)
    · left
      obtain ⟨S₁, S₂, hdS, ⟨w₁, hw₁F, hC₁⟩, ⟨w₂, hw₂F, hC₂⟩⟩ := hω
      have hw₁F' : w₁ ∈ F₁ := Finset.mem_coe.mp hw₁F
      have hw₂F' : w₂ ∈ F₂ := Finset.mem_coe.mp hw₂F
      have hev := eventually_joint hT hw₁F hw₂F
        (hsE w₁ (hF1U w₁ hw₁F')) (htE w₁ (hF1U w₁ hw₁F'))
        (hsE w₂ (hF2U w₂ hw₂F')) (htE w₂ (hF2U w₂ hw₂F'))
        hn hC₁ hC₂ hdS
      filter_upwards [hev] with k hk
      exact hk
    · exact .inr hn
  have hE1 : P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ≤ _ :=
    outer_le_of_eventually P _ D _ hDmeas hbound Subset.rfl
  change P Lset ≤ _
  calc P Lset ≤ P ({ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ {ω : Ω | ¬ good (N ω)}) :=
        measure_mono hsub
    _ ≤ P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} + P {ω : Ω | ¬ good (N ω)} := measure_union_le _ _
    _ = P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} := by rw [hN₀, add_zero]
    _ ≤ _ := hE1

end UGrid

/-- Theorem `powerDisjointUnion` proving the `PowerDisjointUnion` target. -/
theorem powerDisjointUnion : PowerDisjointUnion := by
  classical
  intro α hα W₁ W₂ hW₁ hW₂ Ω _ P _ N B hc
  let D : Set WinSpec → Set WinSpec → Set Ω := fun A C =>
    {ω : Ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      (∃ w ∈ A, WinCert (N ω) (B ω) w S₁) ∧
      (∃ w ∈ C, WinCert (N ω) (B ω) w S₂)}
  let A : Set WinSpec → Set Ω := fun W =>
    {ω : Ω | ∃ w ∈ W, w.z ≤ WinScore (N ω) (B ω) w}
  have hDmono : ∀ (a b a' b' : Set WinSpec), a ⊆ a' → b ⊆ b' → D a b ⊆ D a' b' := by
    intro a b a' b' ha hb ω hω
    obtain ⟨S₁, S₂, hdS, ⟨w₁, hw₁, hC₁⟩, ⟨w₂, hw₂, hC₂⟩⟩ := hω
    exact ⟨S₁, S₂, hdS, ⟨w₁, ha hw₁, hC₁⟩, ⟨w₂, hb hw₂, hC₂⟩⟩
  have hLsub : {ω : Ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      (∃ w ∈ W₁, WinCert (N ω) (B ω) w S₁) ∧
      (∃ w ∈ W₂, WinCert (N ω) (B ω) w S₂)} ⊆
      ⋃ (F₁ : Finset WinSpec) (_ : (↑F₁ : Set WinSpec) ⊆ W₁)
        (F₂ : Finset WinSpec) (_ : (↑F₂ : Set WinSpec) ⊆ W₂), D (↑F₁) (↑F₂) := by
    intro ω hω
    obtain ⟨S₁, S₂, hdS, ⟨w₁, hw₁, hC₁⟩, ⟨w₂, hw₂, hC₂⟩⟩ := hω
    have hsub1 : (↑({w₁} : Finset WinSpec) : Set WinSpec) ⊆ W₁ := by
      intro x hx
      have hx' := Finset.mem_coe.mp hx
      have hxeq : x = w₁ := Finset.mem_singleton.mp hx'
      subst hxeq
      exact hw₁
    have hsub2 : (↑({w₂} : Finset WinSpec) : Set WinSpec) ⊆ W₂ := by
      intro x hx
      have hx' := Finset.mem_coe.mp hx
      have hxeq : x = w₂ := Finset.mem_singleton.mp hx'
      subst hxeq
      exact hw₂
    simp only [Set.mem_iUnion]
    refine ⟨{w₁}, hsub1, {w₂}, hsub2, ?_⟩
    exact ⟨S₁, S₂, hdS, ⟨w₁, by simp, hC₁⟩, ⟨w₂, by simp, hC₂⟩⟩
  have hB : ∀ (F₁ F₂ : Finset WinSpec), (↑F₁ : Set WinSpec) ⊆ W₁ →
      (↑F₂ : Set WinSpec) ⊆ W₂ → P (D (↑F₁) (↑F₂)) ≤ P (A W₁) * P (A W₂) := by
    intro F₁ F₂ hsub1 hsub2
    refine (UGrid.finite_family_bound hc F₁ F₂).trans ?_
    apply mul_le_mul'
    · exact measure_mono (by rintro ω ⟨w, hw, hzw⟩; exact ⟨w, hsub1 hw, hzw⟩)
    · exact measure_mono (by rintro ω ⟨w, hw, hzw⟩; exact ⟨w, hsub2 hw, hzw⟩)
  exact UGrid.outer_bound_of_finite P W₁ W₂ hW₁ hW₂ D hDmono _ hLsub _ hB

end TetrominoDeposition.Cell
