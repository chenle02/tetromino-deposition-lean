module

public import TetrominoDeposition.Ordered.Invariance

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

variable {rs : List (Radius Ω F)}

omit [MeasurableSpace Ω] in
lemma first_mem {ω : Ω} (hs : first ν rs ω = some r) : r ∈ rs ∧ ω ∈ good ν r := by
  induction rs with
  | nil => simp [first] at hs
  | cons s rs ih =>
    rw [first] at hs
    split at hs
    · cases hs
      exact ⟨List.mem_cons_self, by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hs).1, (ih hs).2⟩

omit [MeasurableSpace Ω] in
lemma exchange_cons (ν : Measure F) (r : Radius Ω F) (rs : List (Radius Ω F)) (ω : Ω) :
    exchange ν (r :: rs) ω =
      if ω ∈ good ν r then r.swap ω else exchange ν rs ω := by
  by_cases h : ω ∈ good ν r <;> simp [exchange, first, h]

omit [MeasurableSpace Ω] in
lemma tail_preserves (ν : Measure F) (hn : ∀ s ∈ rs, Nested r s) (ω : Ω) :
    exchange ν rs ω ∈ good ν r ↔ ω ∈ good ν r := by
  unfold exchange
  cases he : first ν rs ω with
  | none => rfl
  | some s => exact (hn s (first_mem he).1).good_swap ν ω

lemma first_exchange (h : ∀ r ∈ rs, FixedLaws P ν w r)
    (hn : rs.Pairwise Nested) (ω : Ω) :
    first ν rs (exchange ν rs ω) = first ν rs ω := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hn
    obtain ⟨hr, hs⟩ := List.forall_mem_cons.mp h
    rw [exchange_cons, first, first]
    by_cases hg : ω ∈ good ν r
    · rw [ite_eq_left hg, ite_eq_left ((hr.good_swap _).mpr hg), ite_eq_left hg]
    · rw [ite_eq_right hg, ite_eq_right (mt (tail_preserves ν hp ω).mp hg), ite_eq_right hg]
      exact ih hs ht

lemma exchange_twice (h : ∀ r ∈ rs, FixedLaws P ν w r)
    (hn : rs.Pairwise Nested) : Involutive (exchange ν rs) := by
  intro ω
  rw [exchange, first_exchange h hn]
  cases he : first ν rs ω with
  | none => simp [exchange, he]
  | some r => simp [exchange, he, (h r (first_mem he).1).swap_twice ω]

lemma exchange_weights [IsProbabilityMeasure ν] (h : ∀ r ∈ rs, FixedLaws P ν w r) :
    ∀ᵐ ω ∂P, ω ∈ stopped ν rs → ∀ k, w (exchange ν rs ω) k = w ω (!k) := by
  have hall : ∀ᵐ ω ∂P, ∀ r ∈ rs, ω ∈ good ν r → ∀ k, w (r.swap ω) k = w ω (!k) := by
    induction rs with
    | nil => exact Eventually.of_forall (by simp)
    | cons r rs ih =>
      obtain ⟨hr, hs⟩ := List.forall_mem_cons.mp h
      filter_upwards [hr.good_weights, ih hs] with ω hw ht
      exact List.forall_mem_cons.mpr ⟨hw, ht⟩
  filter_upwards [hall] with ω hw
  intro hs
  unfold exchange
  cases he : first ν rs ω with
  | none => exact (hs he).elim
  | some r => exact hw r (first_mem he).1 (first_mem he).2

end TetrominoDeposition.Ordered
