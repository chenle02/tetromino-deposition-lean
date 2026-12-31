/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.StoppedChoice
public import TetrominoDeposition.Cell.DeliveryJoin
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma extend_delivery (hc : MarkedClocks α P N M) (ht : t ≤ u) (hu : u ≤ l)
    {G : ℤ → Prop} {A : ℤ → Prop} {V U : ℤ → ℝ} {J : Ω → ℤ}
    (hi : IndepFun J (atCut u ∘ recordOf N (marks ∘ M)) P) (hm : Measurable J)
    (hd : 0 ≤ D)
    (hf : ∀ z, G z → P.real (failedAt N M t u A V z (U z)) ≤ D)
    {B : Set Ω} {r : ℝ} (hb : P.real B ≤ r)
    (hs : ∀ᵐ ω ∂P, ω ∉ B → G (J ω) ∧
      ∃ k ∈ weightsAt (N ω) (marks (M ω)) u l (J ω) y, c ≤ (k:ℝ)+U (J ω)) :
    P.real (failedAt N M t l A V y c) ≤ r+D := by
  have hp := stop_choice hc ht hi hm hd hf
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add hb hp))
  filter_upwards [hs] with ω h h₁
  by_cases hB : ω ∈ B
  · exact .inl hB
  obtain ⟨hg,k,hk,hk'⟩ := h hB
  exact .inr ⟨hg,fun h₂ => h₁ (deliver_join ht hu hk hk' h₂)⟩

end Chord

end TetrominoDeposition.Cell
