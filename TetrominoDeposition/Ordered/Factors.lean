module

public import TetrominoDeposition.Ordered.Transfer

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

namespace Blocks

/-- Multiplier before any stop. A trial contributes θ. -/
def gain (B : Blocks Ω F J b) (θ : ℝ) (j : Fin J) (k : Fin b) (x : Ω) :=
  if x ∈ B.trial j k then θ else 1

def step (B : Blocks Ω F J b) (ν : Measure F) (θ : ℝ)
    (j : Fin J) (k : Fin b) (x : Ω) :=
  if x ∈ good ν (B.atRadius j k) then 0 else B.gain θ j k x

def score (B : Blocks Ω F J b) (ν : Measure F) (θ : ℝ)
    (a : Fin J → Fin b) (S : Finset (Fin J)) (x : Ω) :=
  ∏ i ∈ S, B.step ν θ i (a i) x

omit [MeasurableSpace Ω] [MeasurableSpace F] in
lemma one_le_gain (B : Blocks Ω F J b) (ht : 1 < θ) (j : Fin J) (k : Fin b) (x : Ω) :
    1 ≤ B.gain θ j k x := by
  unfold gain
  split <;> first | exact ht.le | exact le_rfl

omit [MeasurableSpace Ω] in
lemma step_bounds (B : Blocks Ω F J b) (ν : Measure F) (ht : 1 < θ)
    (j : Fin J) (k : Fin b) (x : Ω) :
    0 ≤ B.step ν θ j k x ∧ B.step ν θ j k x ≤ θ := by
  have h : 0 ≤ θ := le_trans zero_le_one ht.le
  unfold step gain
  split_ifs <;> simp [ht.le, h]

omit [MeasurableSpace Ω] in
lemma score_bounds (B : Blocks Ω F J b) (ν : Measure F) (ht : 1 < θ)
    (a : Fin J → Fin b) (S : Finset (Fin J)) (x : Ω) :
    0 ≤ B.score ν θ a S x ∧ B.score ν θ a S x ≤ θ ^ S.card := by
  constructor
  · exact Finset.prod_nonneg fun i _ => (B.step_bounds ν ht i (a i) x).1
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => (B.step_bounds ν ht i (a i) x).1)
      fun i _ => (B.step_bounds ν ht i (a i) x).2

end Blocks

variable [IsProbabilityMeasure ν]

lemma BlockLaws.score_meas (h : BlockLaws P ν w B U K)
    (θ : ℝ) (a : Fin J → Fin b) (S : Finset (Fin J)) :
    Measurable (B.score ν θ a S) := by
  apply Finset.measurable_prod
  intro i _
  exact Measurable.ite (h.fixed i (a i)).good_meas measurable_const
    (Measurable.ite (h.trial_meas i (a i)) measurable_const measurable_const)

omit [IsProbabilityMeasure ν] in
lemma Change.earlier_score {j : Fin J} {k : Fin b} {π : Measure (Ω × Ω)}
    (h : Change m ν B U K j k π) (θ : ℝ) (a : Fin J → Fin b) {S : Finset (Fin J)}
    (hs : ∀ i ∈ S, i < j) :
    ∀ᵐ z ∂π, B.score ν θ a S z.1 = B.score ν θ a S z.2 := by
  filter_upwards [h.earlier] with z hz
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨hg, ht⟩ := hz i (hs i hi) (a i)
  simp only [Blocks.step, Blocks.gain, hg, ht]

end TetrominoDeposition.Ordered
