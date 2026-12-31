/-
Le Chen. A first success in independent trials. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Failures
public import TetrominoDeposition.Ring.Blocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [IsProbabilityMeasure ν] {Z : Ω → ℕ → E} {c : E}

omit [MeasurableSingletonClass E] [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
lemma IID.later (h : IID P ν Z) (n : ℕ) : IID P ν (Ring.later n ∘ Z) :=
  ⟨Measurable.of_eval fun _ => h.1.eval,
    h.2.1.precomp (g := fun i => n+i) (fun _ _ => Nat.add_left_cancel),
    fun i => h.2.2 (n+i)⟩

omit [IsProbabilityMeasure P] in
lemma IID.miss (h : IID P ν Z) (c : E) (n : ℕ) :
    P.real {ω | ∀ i < n, Z ω i ≠ c} = (1-ν.real {c})^n := by
  have eq : {ω | ∀ i < n, Z ω i ≠ c} =
      ⋂ i ∈ Finset.range n, (fun ω => Z ω i) ⁻¹' ({c}ᶜ : Set E) := by
    ext
    simp
  rw [eq,measureReal_def,h.2.1.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => ({c}ᶜ : Set E)) (fun _ _ => (measurableSet_singleton c).compl),
    ENNReal.toReal_prod]
  calc
    _ = ∏ _i ∈ Finset.range n, (1-ν.real {c}) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Measure.map_apply (show Measurable (fun ω => Z ω i) from h.1.eval)
        (measurableSet_singleton c).compl, (h.2.2 i).map_eq, ← measureReal_def,
        probReal_compl_eq_one_sub (measurableSet_singleton c)]
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

lemma IID.hit_ae (h : IID P ν Z) (hc : 0 < ν.real {c}) :
    ∀ᵐ ω ∂P, ∃ i, Z ω i = c := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have hu : ν.real {c} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply le_antisymm _ measureReal_nonneg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self _ hc))
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← h.miss c n]
  exact measureReal_mono fun ω hn i _ he => hn ⟨i,he⟩

lemma IID.recurrent (h : IID P ν Z) (hc : 0 < ν.real {c}) :
    ∀ᵐ ω ∂P, Recurrent c (Z ω) :=
  ae_all_iff.mpr fun n => (h.later n).hit_ae hc

lemma IID.first_mass (h : IID P ν Z) (hc : 0 < ν.real {c}) (n : ℕ) :
    P.real {ω | failures c (Z ω) = n} = (1-ν.real {c})^n * ν.real {c} := by
  let D (m : ℕ) := {ω | ∀ i < m, Z ω i ≠ c}
  have hd : MeasurableSet (D (n+1)) := by
    refine test_forall fun i => test_imp (test_const _) ?_
    exact
      ((show Measurable (fun ω => Z ω i) from h.1.eval) (measurableSet_singleton c)).compl
  have he : {ω | failures c (Z ω) = n} =ᵐ[P] D n \ D (n+1) := by
    filter_upwards [h.hit_ae hc] with ω hω
    change failures c (Z ω) = n ↔ (∀ i < n, Z ω i ≠ c) ∧ ¬∀ i < n+1, Z ω i ≠ c
    rw [first_eq hω]
    constructor
    · exact fun ⟨ha,hb⟩ => ⟨ha,fun hh => hh n (Nat.lt_succ_self _) hb⟩
    · rintro ⟨ha,hb⟩
      refine ⟨ha,?_⟩
      by_contra hn
      refine hb fun i hi => ?_
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hl
      · exact hn
      · exact ha i hl
  have hs : D (n+1) ⊆ D n := fun _ hx i hi => hx i (Nat.lt_succ_of_lt hi)
  rw [measureReal_congr he, measureReal_sdiff hs hd]
  unfold D
  rw [h.miss,h.miss,pow_succ]
  ring

end TetrominoDeposition.Ring
