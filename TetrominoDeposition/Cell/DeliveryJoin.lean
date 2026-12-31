/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.FreshTrackingTarget
public import TetrominoDeposition.Cell.JoinRoute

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

variable {A : ℤ → Prop} {V : ℤ → ℝ}

lemma deliver_instant (n : Counts) (b : Marks) (t : Time) (hy : A y) :
    delivers n b t t y A V (V y) :=
  ⟨y,hy,0,⟨[],.stop (fun _ hv => (hv.1.not_ge hv.2).elim)⟩,by simp⟩

lemma deliver_join (ht : t ≤ u) (hu : u ≤ l)
    {k : ℤ} (hk : k ∈ weightsAt n b u l z y)
    (hc : c ≤ (k:ℝ) + p) (hb : delivers n b t u z A V p) :
    delivers n b t l y A V c := by
  obtain ⟨j,hj,i,⟨cs,hs⟩,hi⟩ := hb
  obtain ⟨ds,hd⟩ := hk
  exact ⟨j,hj,i+k,⟨ds++cs,join_route ht hu hd hs⟩,by push_cast;linarith⟩

end Chord

end TetrominoDeposition.Cell
