module

public import TetrominoDeposition.Cell.CertificateRows

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}

variable [DecidableEq ι] [∀ i, LinearOrder (X i)]
  (up : Bool) {A : Set (κ → Certificate X)} (base : κ)
  {s : Finset ι} {i : ι}

/-- Once a tuple succeeds, only the position using i must keep
an entry at least as favorable there. -/
lemma preserve_tuple {c : κ → Certificate X} (hi : i ∉ s)
    (y : Columns κ X) (z w : κ → X i) (j : κ)
    (hj : ∀ k, c k i ≠ none → k = j)
    (hz : ∀ k, Accepts up (c k) (readRows base s (update y i z) k))
    (hw : if up then z base ≤ w j else w j ≤ z base) :
    ∀ k, Accepts up (c k) (readRows base (insert i s) (update y i w) k) := by
  intro k l a ha
  have h := hz k l a ha
  by_cases hl : l = i
  · subst l
    have hk := hj k (by rw [ha]; simp)
    subst k
    cases up <;> simp [readRows,hi] at h hw ⊢
    · exact hw.trans h
    · exact h.trans hw
  · simpa [readRows,hl] using h

/-- One entire marginal of the old event is contained in the
new event, possibly in a different position. -/
lemma cover_column [Fintype κ] [Fintype (X i)] (hs : ∀ c ∈ A, Separate c)
    (hi : i ∉ s) (y : Columns κ X) :
    let U := {z | update y i z ∈ matching up A base s}
    let V := {z | update y i z ∈ matching up A base (insert i s)}
    ∃ j : κ, (fun w : κ → X i => w j) ⁻¹' ((fun z => z base) '' U) ⊆ V := by
  intro U V
  by_cases hu : U.Nonempty
  · obtain ⟨z,hz,he⟩ := extreme_entry up base hu
    obtain ⟨c,hc,hz'⟩ := hz
    obtain ⟨j,hj⟩ := one_position base (hs c hc) i
    refine ⟨j,?_⟩
    rintro w ⟨v,hv,hvj⟩
    change v base = w j at hvj
    exact ⟨c,hc,preserve_tuple up base hi y z w j hj hz' (by rw [← hvj]; exact he _ hv)⟩
  · exact ⟨base,by simp [Set.not_nonempty_iff_eq_empty.mp hu]⟩

end TetrominoDeposition.Cell
