/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.NestedEvent
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofNestedReal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

/-- One measurable exceptional event works for all cuts and all pairs
of eligible paths. The sets of failed tests need no measurability. -/
lemma nested_most {ρ e : ℝ} (hρ : ρ ∈ Ioo 0 (1/2)) (he : 0 < e) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (C : ℝ) (k : ℕ), 0 ≤ C → 0 < k →
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℝ, 1 ≤ n →
    ∀ (Ω : Type u) (A : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
      (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (Out : ℕ → A → (Ω → ℝ≥0∞) → Prop),
      Nested P (scales ρ n) k C q centres first child Out →
      ∃ E, MeasurableSet E ∧ P.real Eᶜ ≤ K * n^(-c) ∧
        ∀ ω ∈ E, ∀ (F G : ℕ → Prop) (a : ℕ → A), Most ρ n (e/2) F →
          (∀ j ∈ scales ρ n, F j → ¬ G j →
            a j ∈ centres j ∧ 1 ≤ first j (a j) ω ∧
            ∀ i ∈ scales ρ n, F i → ¬ G i → i+k ≤ j → 1 ≤ child j (a j) i (a i) ω) →
          Most ρ n e G := by
  obtain ⟨q,hq,hq',h⟩ := nested_real.{u,v} (e/2) (half_pos he)
  refine ⟨q,hq,hq',fun C k hC hk => ?_⟩
  obtain ⟨K,c,hK,hc,h'⟩ := h C k (1-ρ/2) (1-ρ/4) hC hk
    (by linarith [hρ.2]) (by linarith [hρ.1])
  refine ⟨K,c,hK,hc,fun n hn Ω A _ P centres first child Out hN => ?_⟩
  let I := scales ρ n
  let B := {ω | ∃ b ⊆ I, e/2*(I.card:ℝ) < b.card ∧ Seen k centres first child b ω}
  have hu : P B ≤ ENNReal.ofReal (K*n^(-c)) := h' n hn Ω A P centres first child Out hN
  refine ⟨(toMeasurable P B)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measureReal_def,measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hu
  intro ω hω F G a hF hG
  let Z : ℕ → Prop := fun j => F j → G j
  have h₂ : Most ρ n (e/2) Z := by
    refine ⟨hF.1,le_of_not_gt fun hbad => hω (subset_toMeasurable _ _ ?_)⟩
    refine ⟨_,?_,hbad,a,?_⟩
    · intro j hj
      simp only [Finset.mem_filter] at hj
      exact hj.1
    intro j hj
    obtain ⟨hi,hf,hg⟩ := (show j ∈ I ∧ F j ∧ ¬ G j by simpa [Z] using hj)
    obtain ⟨ha,hb,hh⟩ := hG j hi hf hg
    refine ⟨ha,hb,fun i h' => ?_⟩
    obtain ⟨hi',hf',hg'⟩ := (show i ∈ I ∧ F i ∧ ¬ G i by simpa [Z] using h')
    exact hh i hi' hf' hg'
  exact split_most hF h₂ (by linarith) (fun _ _ hf h => h hf)

end TetrominoDeposition.Sh.Upright.Refill
