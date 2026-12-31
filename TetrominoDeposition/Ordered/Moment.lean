module

public import TetrominoDeposition.Ordered.Step

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

variable [IsProbabilityMeasure ν]

lemma BlockLaws.score_int (h : BlockLaws P ν w B U K) (ht : 1 < θ)
    (a : Fin J → Fin b) (S : Finset (Fin J)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (B.score ν θ a S) μ :=
  int_of_le (h.score_meas θ a S) (fun x => (B.score_bounds ν ht a S x).1)
    (fun x => (B.score_bounds ν ht a S x).2) μ

/-- Weighted exponential moment restricted to paths that have not stopped. -/
lemma BlockLaws.survival (h : BlockLaws P ν w B U K)
    [IsFiniteMeasure (weighted P w)] (ht : 1 < θ) (hK : 0 < K)
    (hk : (θ - 1) * K ≤ 1 / 2) (a : Fin J → Fin b) (S : Finset (Fin J)) :
    let m := weighted P w
    (∫ x, B.score ν θ a S x ∂m) ≤ m.real univ + θ ^ S.card * m.real Uᶜ := by
  let m := weighted P w
  induction S using Finset.induction_on_max with
  | empty =>
    simp [Blocks.score, integral_const, measureReal_nonneg]
  | insert j S hlt ih =>
    have hj : j ∉ S := fun hj => (lt_irrefl j) (hlt j hj)
    obtain ⟨π, hπ⟩ := h.changes j (a j)
    have hg := (h.fixed j (a j)).good_meas
    have hf := h.score_meas θ a S
    have hn (x : Ω) := (B.score_bounds ν ht a S x).1
    have hb (x : Ω) := (B.score_bounds ν ht a S x).2
    have htr := hπ.transport hK hf hn hb (hπ.earlier_score θ a hlt) hg
    have ht0 : 0 < θ := lt_trans zero_lt_one ht
    have hi := extend_score hg (h.trial_meas j (a j)) h.typical ht hk (h.score_int ht a S m)
      hn (pow_nonneg ht0.le S.card) hb htr _ (h.score_int ht a (insert j S) m)
      (fun x => Finset.prod_insert hj)
    dsimp only at ih ⊢
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    exact hi.trans (by dsimp [m]; linarith)

end TetrominoDeposition.Ordered
