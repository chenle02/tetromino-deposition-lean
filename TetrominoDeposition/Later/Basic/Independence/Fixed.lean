/- Le Chen. T:independence. Interaction mass and fixed-count launches. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Words

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma catalogue : ∀ g : Mark,
    (Cell.interacting g ↔ 2 ≤ Landing.width g ∨ g.2 = true) ∧
    (¬Cell.interacting g ↔ g = (19,false) ∨ g = (1,false)) := by
  unfold Cell.interacting
  decide

lemma mass_eq (μ : Measure Mark) :
    interactionMass μ = μ.real {g : Mark | 2 ≤ Landing.width g ∨ g.2 = true} := by
  unfold interactionMass
  exact congrArg μ.real (Set.ext fun g => (catalogue g).1)

lemma mass_zero : interactionMass μ = 0 ↔
    ∀ g : Mark, μ {g} ≠ 0 → g = (19, false) ∨ g = (1, false) := by
  have e : interactionMass μ = 0 ↔ ∀ᵐ g ∂μ, ¬ Cell.interacting g := by
    rw [interactionMass, measureReal_eq_zero_iff, ae_iff]
    simp only [not_not]
  rw [e, ae_iff_of_countable]
  simp_rw [fun g => (catalogue g).2]

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {n : ℕ} {X : S → Fin n → ZMod L} {G : S → Fin n → Mark}

lemma atom {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    {Y : S → E} {ν : Measure E} (h : HasLaw Y ν P) (y : E) :
    P (Y ⁻¹' {y}) = ν {y} := by
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton y), h.map_eq]

lemma empty_pos (ha : Admissible L μ) (hr : CountRun μ P n X G) (x : ZMod L) :
    P {ω | dropProfile (X ω) (G ω) x = 0} ≠ 0 := by
  have h : ∀ᵐ g ∂μ, μ {g} ≠ 0 := ae_iff_of_countable.mpr fun _ e => e
  obtain ⟨g,hg⟩ := h.exists
  let u : Fin n → ZMod L := fun _ => x+1
  let v : Fin n → Mark := fun _ => g
  have hp : P ((X ⁻¹' {u}) ∩ (G ⁻¹' {v})) ≠ 0 := by
    rw [hr.2.2.2.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton u)
      (measurableSet_singleton v), atom (hr.1.hasLaw_pi hr.2.1), atom (hr.2.2.1.1.hasLaw_pi hr.2.2.1.2),
      Measure.pi_singleton, Measure.pi_singleton]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => hg)
    rw [uniformOn_univ, Measure.count_singleton, ZMod.card]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
  intro hz
  apply hp
  refine measure_mono_null ?_ hz
  rintro ω ⟨hu,hv⟩
  change X ω = u at hu
  change G ω = v at hv
  change dropProfile _ _ x = 0
  rw [hu,hv,dropProfile]
  apply (zero_iff x _).mpr
  · intro a ha'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha'
    exact next_misses x (ha.2 g hg)
  · intro a ha'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha'
    exact ha.2 g hg

lemma fixed (ha : Admissible L μ) (hn : 1 ≤ n) (hr : CountRun μ P n X G) :
    ¬ iIndepFun (fun x ω => dropProfile (X ω) (G ω) x) P := by
  intro hi
  have hall : ∀ᵐ ω ∂P, ∀ i, Landing.width (G ω i) < L := by
    refine ae_all_iff.mpr fun i => ?_
    exact ((hr.2.2.1.2 i).ae_iff (p := fun g => Landing.width g < L)
      (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ha.2)
  have hzero : P (⋂ x ∈ (Finset.univ : Finset (ZMod L)),
      (fun ω => dropProfile (X ω) (G ω) x) ⁻¹' ({0} : Set ℝ)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hall)
    intro ω hω hw
    let w := List.ofFn fun i => (X ω i, G ω i)
    have hf : Fits w := by
      intro a ha'
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha'
      exact hw i
    exact not_all_zero hf (by intro he; have := congrArg List.length he; simp [w] at this; omega)
      (fun x => mem_iInter₂.mp hω x (Finset.mem_univ x))
  rw [hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => ({0} : Set ℝ))
    (fun _ _ => measurableSet_singleton _)] at hzero
  exact (Finset.prod_ne_zero_iff.mpr fun x _ => empty_pos ha hr x) hzero

end TetrominoDeposition.Later.Basic.Columns
