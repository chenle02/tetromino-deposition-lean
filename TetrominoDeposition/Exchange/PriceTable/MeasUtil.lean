/-
Le Chen. Pointwise limit and countable piece measurability helpers.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.TimeCont

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma passage_le {n : Counts} {b : Marks} {s t : Time} (hst : t ≤ s) (x y : ℤ) :
    passage n b s t x y = if x = y then 0 else ⊥ := by
  have hwin : Ioc s t = (∅ : Set Time) := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact (not_lt_of_ge hst) (h1.trans_le h2)
  have hw : weightsAt n b s t x y = (if x = y then {0} else ∅) := by
    ext q
    constructor
    · rintro ⟨cs, hcs⟩
      rw [hwin] at hcs
      have hpair : x = y ∧ q = 0 := by
        cases hcs with
        | stop => exact ⟨rfl, rfl⟩
        | step hu => exact absurd hu (by simp)
      by_cases hxy : x = y
      · simp [hxy, hpair.2]
      · exact absurd hpair.1 hxy
    · intro hq
      by_cases hxy : x = y
      · subst hxy
        simp at hq
        subst hq
        exact ⟨[], by rw [hwin]; exact .stop (by simp)⟩
      · simp [hxy] at hq
  unfold passage
  rw [hw]
  by_cases hxy : x = y <;> simp [hxy]

lemma measurable_limit_on {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (Dom : Set α) (hDom : MeasurableSet Dom) (S : Set Ω) (hS : MeasurableSet S)
    (F : α × Ω → ℝ) (seq : ℕ → α × Ω → ℝ)
    (hseq : ∀ m, Measurable (seq m))
    (hlim : ∀ a ∈ Dom, ∀ ω ∈ S, Tendsto (fun m => seq m (a, ω)) atTop (nhds (F (a, ω)))) :
    Measurable (fun p : α × Ω => if p.1 ∈ Dom ∧ p.2 ∈ S then F p else 0) := by
  have hcond : MeasurableSet {p : α × Ω | p.1 ∈ Dom ∧ p.2 ∈ S} :=
    (hDom.preimage measurable_fst).inter (hS.preimage measurable_snd)
  have hm (m : ℕ) : Measurable (fun p : α × Ω => if p.1 ∈ Dom ∧ p.2 ∈ S then seq m p else 0) :=
    Measurable.ite hcond (hseq m) measurable_const
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.1 ∈ Dom ∧ p.2 ∈ S
  · simpa [hp] using hlim p.1 hp.1 p.2 hp.2
  · simp [hp]

lemma measurable_of_pieces {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (Dom : ℕ → Set α) (hDom : ∀ k, MeasurableSet (Dom k))
    (hcover : ∀ a : α, ∃ k : ℕ, a ∈ Dom k)
    (H : α × Ω → ℝ) (g : ℕ → α × Ω → ℝ)
    (hg : ∀ k, Measurable (g k))
    (heq : ∀ k a ω, a ∈ Dom k → g k (a, ω) = H (a, ω)) :
    Measurable H := by
  intro T hT
  have heqpre : H ⁻¹' T = ⋃ k : ℕ, (Dom k ×ˢ (Set.univ : Set Ω)) ∩ (g k ⁻¹' T) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := hcover p.1
      refine ⟨k, hk, ?_⟩
      rw [heq k p.1 p.2 hk]
      exact hp
    · rintro ⟨k, hk, hgk⟩
      rw [← heq k p.1 p.2 hk]
      exact hgk
  rw [heqpre]
  apply MeasurableSet.iUnion
  intro k
  exact ((hDom k).prod MeasurableSet.univ).inter ((hg k) hT)

end TetrominoDeposition.Exchange.PriceTable
