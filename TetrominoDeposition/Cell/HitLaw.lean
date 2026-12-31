module

public import TetrominoDeposition.Cell.SplitTarget
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Ω → ℕ → Bool} {α : unitInterval}

def mask (n k : ℕ) (b : Bool) : Prop := k < n ∧ b = true

lemma hits_repr (l n : ℕ) (b : ℕ → Bool) :
    hits b l n = Set.ncard {k | mask n k (b (l+k))} := by
  have he : {k | mask n k (b (l+k))} =
      ↑((Finset.range n).filter fun k => b (l+k) = true) := by
    ext k
    simp [mask]
  rw [he, Set.ncard_coe_finset]
  rfl

lemma hits_measurable (l n : ℕ) : Measurable (fun b => hits b l n) := by
  simp_rw [hits_repr]
  exact measurable_ncard.comp (MeasurableEquiv.setOfPred.measurable.comp
    (Measurable.of_eval fun k => (measurable_of_countable (mask n k)).comp
      (measurable_pi_apply (l+k))))

/-- Count true marks on a fixed block by taking the cardinal of a Bernoulli subset. -/
lemma hits_law (mb : Measurable B) (hi : iIndepFun (fun k ω => B ω k) P)
    (hb : ∀ k, HasLaw (fun ω => B ω k) (bernoulliMeasure true false α) P)
    (l n : ℕ) : HasLaw (fun ω => hits (B ω) l n) (binomial n α) P := by
  have hm : ∀ k, Measurable (mask n k) := fun _ => measurable_of_countable _
  have hs := (hi.precomp (g := fun k => l + k) (fun _ _ => Nat.add_left_cancel)).comp
    (mask n) hm
  have hl : ∀ k, HasLaw (fun ω => mask n k (B ω (l+k)))
      (bernoulliMeasure (k ∈ Iio n) False α) P := by
    intro k
    have he : HasLaw (mask n k) (bernoulliMeasure (k ∈ Iio n) False α)
        (bernoulliMeasure true false α) := by
      refine ⟨(hm k).aemeasurable, ?_⟩
      rw [map_bernoulliMeasure]
      simp [mask]
    exact he.comp (hb (l+k))
  have hu := hs.hasLaw_infinitePi hl
    (Measurable.of_eval fun k => (hm k).comp mb.eval).aemeasurable
  refine ⟨((hits_measurable l n).comp mb).aemeasurable, ?_⟩
  have m₁ : Measurable (fun ω k => mask n k (B ω (l+k))) :=
    Measurable.of_eval fun k => (hm k).comp mb.eval
  have m₂ : Measurable (fun p : ℕ → Prop => {k | p k}) := MeasurableEquiv.setOfPred.measurable
  rw [binomial, setBernoulli_eq_map, ← hu.map_eq, Measure.map_map m₂ m₁,
    Measure.map_map measurable_ncard (m₂.comp m₁)]
  exact congrArg (fun f => P.map f) (funext fun ω => hits_repr l n (B ω))

end TetrominoDeposition.Cell
