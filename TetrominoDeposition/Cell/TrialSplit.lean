/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.MissChance
public import TetrominoDeposition.Cell.TrialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T a : Time} {m : ℕ} {x y : ℤ} {g : Mark}

def remaining (N : Ω → Counts) (B : Ω → Marks) (A : Set Catalogue) (m : ℕ) (x y : ℤ) :=
  ((atCut 1 ∘ recordOf N B) ⁻¹' A) ∩ ((resumeAt 1 ∘ recordOf N B) ⁻¹' blocked m x y)

lemma remaining_mass (h : Inputs μ P N B) {A : Set Catalogue} (ha : MeasurableSet A)
    (m : ℕ) (x y : ℤ) :
    P.real (remaining N B A m x y) =
      P.real ((atCut 1 ∘ recordOf N B) ⁻¹' A) * chance P N B m x y := by
  rw [remaining,independent_test (cut_inputs h 1).1 ha (blocked_meas _ _ _),
    fresh_mass h _ _ (blocked_meas _ _ _)]
  rfl

lemma missed_step (h : Inputs μ P N B) {i : ℤ} (ho : offers g (z-i) (x-i)) (m : ℕ) (y : ℤ) :
    chance P N B (m+1) x y ≤
      trialProb μ g * chance P N B m z y + (1-trialProb μ g) * chance P N B m x y := by
  let A := trial i g
  have hm : MeasurableSet A := trial_meas i g
  let E := remaining N B A m z y
  let F := remaining N B Aᶜ m x y
  have e : chance P N B (m+1) x y ≤ P.real (E ∪ F) := by
    apply real_event_le
    filter_upwards [search_event h.1] with ω hω
    intro hf
    have hf' := (blocked_zero hω.1 (B ω) (m+1 : ℕ) x y).mp hf
    rw [Nat.cast_add,Nat.cast_one,add_comm] at hf'
    by_cases he : atCut 1 (recordOf N B ω) ∈ A
    · refine Or.inl ⟨he,(blocked_shift hω.1 (B ω) 1 m z y).mpr ?_⟩
      obtain ⟨hc,hb⟩ := (trial_stop _ _ _).mp he
      exact lt_of_not_ge fun hs => hf'.not_ge (passage_join_nonneg hω.1 bot_le le_self_add
        (first_offer hω.1 hc hb ho) hs)
    · refine Or.inr ⟨he,(blocked_shift hω.1 (B ω) 1 m x y).mpr ?_⟩
      exact lt_of_not_ge fun hs => hf'.not_ge (passage_join_nonneg hω.1 bot_le le_self_add
        (passage_stay hω.1 bot_le) hs)
  refine (e.trans (measureReal_union_le E F)).trans_eq ?_
  unfold E F A
  rw [remaining_mass h hm,remaining_mass h hm.compl,preimage_compl,
    measureReal_compl (hm.preimage ((atCut_meas 1).comp (record_meas h))),
    probReal_univ,trial_mass h i g]

end TetrominoDeposition.Cell
