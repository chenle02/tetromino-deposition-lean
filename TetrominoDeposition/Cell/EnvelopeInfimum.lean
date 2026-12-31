/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma tail_continuous (v : ℝ → ℝ) (H : TailParameters) (a w s x : ℝ)
    (hq : 0 < q) :
    Continuous (fun k : ℝ => (envelope { H with K := k } v a w s x / x)^q) := by
  refine Continuous.rpow_const ?_ (fun _ => Or.inr hq.le)
  change Continuous (fun k : ℝ =>
    k * durationFactor H s * (edgeDist a w)^(-H.τ) * (max 1 (width v a s w x))^H.ε / x)
  fun_prop

lemma least_usable (hq : 0 < q) (hn : (usable P N M H a q).Nonempty) :
    IsLeast (usable P N M H a q) (sInf (usable P N M H a q)) := by
  let S := usable P N M H a q
  have hl : 1 ∈ lowerBounds S := fun _ hk => hk.1
  have hb : BddBelow S := ⟨1,hl⟩
  refine ⟨⟨le_csInf hn hl,?_⟩,fun _ h => csInf_le hb h⟩
  intro t ht w hw z x hx
  let c := P.real {ω | x < |scoreError P N M t w z ω|}
  let f := fun k : ℝ => (envelope { H with K := k } (velocity P N (marks ∘ M)) a w t x/x)^q
  have hc : IsClosed {k | c ≤ f k} :=
    isClosed_le continuous_const (tail_continuous _ H a w t x hq)
  have hsub : S ⊆ {k | c ≤ f k} := fun _ hk => hk.2 t ht w hw z x hx
  exact closure_minimal hsub hc (csInf_mem_closure hn hb)

end Chord

end TetrominoDeposition.Cell
