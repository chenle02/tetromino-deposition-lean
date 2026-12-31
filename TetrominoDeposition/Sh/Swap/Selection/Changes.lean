/- Le Chen. J3-C. A successful pair preserves every earlier test in every column. -/
module

public import TetrominoDeposition.Sh.Swap.Selection.Pairs
public import TetrominoDeposition.Ordered.Preserve

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
  {P : Measure Ω} {κ : Measure A} {ν : Measure F} {C q : ℝ} {w : Weights Ω}
  {U : Set Ω} {f : Ω × A → Ω} {J b : ℕ} {B : Blocks Ω F J b}

lemma history_read [IsProbabilityMeasure ν]
    (hl : ∀ i a, FixedLaws P ν w (B.atRadius i a))
    (ht : ∀ i a, MeasurableSet (B.trial i a)) (j : Fin J) :
    MeasurableSet {z : Ω × Ω | history B ν j z.1 z.2} := by
  have hc {S : Set Ω} (hs : MeasurableSet S) :
      MeasurableSet {z : Ω × Ω | z.1 ∈ S ↔ z.2 ∈ S} :=
    MeasurableSet.iff (hs.preimage measurable_fst) (hs.preimage measurable_snd)
  unfold history
  refine test_forall fun i => test_imp (test_const (i < j)) ?_
  exact test_forall fun a => (hc (hl i a).good_meas).inter (hc (ht i a))

lemma change_pair [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (hl : ∀ i a, FixedLaws P ν w (B.atRadius i a))
    (ht : ∀ i a, MeasurableSet (B.trial i a)) (hu : MeasurableSet U)
    (hq : 0 < q) (hw : Integrable (mass w) P)
    (hf : Measurable f) (hd : (P.prod κ).map f ≤ ENNReal.ofReal C • P)
    {j : Fin J} {k : Fin b}
    (hs : ∀ x ∈ U ∩ B.trial j k, ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ κ H ∧
      ∀ a ∈ H, mass w (f (x,a)) = mass w x ∧
        f (x,a) ∈ Ordered.good ν (B.atRadius j k) ∧ history B ν j x (f (x,a))) :
    ∃ π, Change (weighted P w) ν B U (C/q) j k π := by
  obtain ⟨π,hπ,h₁,h₂,h₃⟩ := pair_measure
    (V := fun x y => y ∈ Ordered.good ν (B.atRadius j k) ∧ history B ν j x y)
    (hu.inter (ht j k)) hq hw hf hd
    (((hl j k).good_meas.preimage measurable_snd).inter (history_read hl ht j)) hs
  exact ⟨π,hπ,h₁,h₂,h₃.mono fun _ h => h.1,h₃.mono fun _ h => h.2⟩

end Supply

end TetrominoDeposition.Sh.Swap
