/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableEq A]

/-- Test eventual constancy against a term of the sequence. All unions
and intersections are now countable, even for real heights. -/
lemma stable_measurable {f : Ω → ℕ → A} {a : Ω → A}
    (hf : ∀ k, Measurable fun ω => f ω k) (ha : Measurable a) :
    Measurable fun ω => stable (f ω) (a ω) := by
  let E (ω : Ω) (k : ℕ) := ∀ m, k ≤ m → f ω m = f ω k
  have hm (k : ℕ) : MeasurableSet {ω | E ω k} :=
    test_forall fun m => test_imp (test_const _) (measurableSet_eq_fun (hf m) (hf k))
  have he (ω : Ω) (k : ℕ) (h : E ω k) : stable (f ω) (a ω) = f ω k :=
    stable_eq _ (eventually_atTop.mpr ⟨k,h⟩)
  have hd (ω : Ω) (h : ¬∃ k, E ω k) : stable (f ω) (a ω) = a ω := by
    apply pick_default
    intro v hv
    obtain ⟨k,hk⟩ := eventually_atTop.mp hv
    exact h ⟨k, fun m hl => (hk m hl).trans (hk k le_rfl).symm⟩
  intro S hS
  have eq : (fun ω => stable (f ω) (a ω)) ⁻¹' S =
      {ω | ∃ k, E ω k ∧ f ω k ∈ S} ∪ ({ω | ∃ k, E ω k}ᶜ ∩ a ⁻¹' S) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h
      by_cases ex : ∃ k, E ω k
      · obtain ⟨k,hk⟩ := ex
        exact .inl ⟨k,hk,(he ω k hk) ▸ h⟩
      · exact .inr ⟨ex,(hd ω ex) ▸ h⟩
    · rintro (⟨k,hk,h⟩|⟨ex,h⟩)
      · rwa [he ω k hk]
      · rwa [hd ω ex]
  rw [eq]
  exact (test_exists fun k => (hm k).inter (hf k hS)).union
    ((test_exists hm).compl.inter (ha hS))

end TetrominoDeposition.Cell
