/-
Le Chen. Closure of F12c PowerDisjoint from the finite grid product bounds.
Mesh refinement separates finitely many launch timestamps of a disjoint pair of
certificates on good clocks; a measurable-intersection union bound in R>=0_infty
passes to the limit without any measurability hypothesis on the left side.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointFinite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

universe u

open Graphical

namespace DisjCert

/-- Outer-measure limit bound for eventually-increasing measurable approximants. -/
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

end DisjCert

/-- Theorem `powerDisjoint` proving the `PowerDisjoint` target. -/
theorem powerDisjoint : PowerDisjoint := by
  intro α _ y₁ y₂ s₁ t₁ s₂ t₂ hs₁ hs₂ z₁ z₂ Ω _ P _ N B hc
  let T : Time := max t₁ t₂
  let D : ℕ → Set Ω := fun k =>
    DisjCert.gSample s₁ t₁ s₂ t₂ T k N B ⁻¹' DisjCert.joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂
  have hDmeas : ∀ m, MeasurableSet (D m) := fun m =>
    (DisjCert.gSample_meas hc s₁ t₁ s₂ t₂ T m) (to_countable _).measurableSet
  have hbound : ∀ m, P (D m) ≤
      P {ω : Ω | (z₁ : ℝ) ≤ DisjCert.FlatScore (N ω) (B ω) s₁ t₁ y₁} *
      P {ω : Ω | (z₂ : ℝ) ≤ DisjCert.FlatScore (N ω) (B ω) s₂ t₂ y₂} :=
    fun m => DisjCert.finite_bound hc s₁ t₁ s₂ t₂ T m y₁ z₁ y₂ z₂
  let Lset : Set Ω := {ω : Ω | ∃ (S₁ S₂ : Finset Key),
    Disjoint S₁ S₂ ∧ DisjCert.Cert (N ω) (B ω) y₁ s₁ t₁ z₁ S₁ ∧
      DisjCert.Cert (N ω) (B ω) y₂ s₂ t₂ z₂ S₂}
  let N₀ : Set Ω := {ω : Ω | ¬ good (N ω)}
  have hN₀ : P N₀ = 0 := ae_iff.mp (depth_and_good hc.1).2
  have hsub : Lset ⊆ {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ N₀ := by
    intro ω hω
    by_cases hn : good (N ω)
    · left
      obtain ⟨S₁, S₂, hd, hC₁, hC₂⟩ := hω
      have hev := DisjCert.eventually_joint hs₁ hs₂ (le_max_left t₁ t₂) (le_max_right t₁ t₂)
        y₁ z₁ y₂ z₂ hn hC₁ hC₂ hd
      filter_upwards [hev] with k hk
      exact hk
    · exact .inr hn
  have hE : P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ≤ _ :=
    DisjCert.outer_le_of_eventually P _ D _ hDmeas hbound Subset.rfl
  change P Lset ≤ _
  calc P Lset ≤ P ({ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ N₀) := measure_mono hsub
    _ ≤ P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} + P N₀ := measure_union_le _ _
    _ = P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} := by rw [show P N₀ = 0 from hN₀, add_zero]
    _ ≤ _ := hE

end TetrominoDeposition.Cell
