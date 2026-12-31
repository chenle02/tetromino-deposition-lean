/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Events
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Cell.FilmTransfer
public import TetrominoDeposition.Cell.PhysicalModulusBridge
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

open Cell (spent elapsed)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The past contains the clock at the cut. The independent future
starts afresh at zero. Use constant marks in the uncoloured law. -/
lemma split (h : Clocks P N) (a : Time) :
    IndepFun (spent a ∘ N) (elapsed a ∘ N) P ∧ IdentDistrib (elapsed a ∘ N) N P P := by
  let g : Mark := (1,true)
  have hi : Inputs (Measure.dirac g) P N (fun _ _ => g) := by
    refine ⟨h,measurable_const,indepFun_const_right _ _,
      (h.2.2.1.comp (fun _ _ => g) (fun _ => measurable_const)).precomp
        (show Function.Injective (fun j : ℤ × ℕ => (Encodable.encode j : ℤ)) from
          Nat.cast_injective.comp Encodable.encode_injective),
      fun _ => ⟨aemeasurable_const,?_⟩⟩
    simp [Measure.map_const]
  exact Cell.uncolour_law hi a

lemma elapsed_clocks (h : Clocks P N) (a : Time) : Clocks P (elapsed a ∘ N) := by
  have law := (split h a).2.symm
  have m := (Cell.elapsed_meas a).comp h.1
  refine ⟨m, ?_, Cell.Chord.carry_independence h.1 m law (fun i f => f i)
    (fun _ => measurable_pi_apply _) h.2.2.1, ?_, ?_⟩
  · filter_upwards [regular_ae h] with ω hω
    intro i
    obtain ⟨e,g₁,g₂,_⟩ := Cell.elapsed_regular hω a i
    exact ⟨e,g₁,g₂⟩
  · intro i n t ht
    exact Cell.Chord.carry_independence h.1 m law
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (h.2.2.2.1 i n t ht)
  · intro i s t hst
    have hm : Measurable (fun f : Counts => f i t - f i s) := by fun_prop
    exact (law.comp hm).hasLaw (h.2.2.2.2 i s t hst)

/-- The fixed window can be moved before applying the penalty,
without changing its bar reward. -/
lemma resume_moves {n : Counts} (hn : good n) (a : Time) {s t : Time} (hst : s ≤ t)
    {x y : ℤ} {cs : List ℤ} {v : ℝ} :
    moves (3/4) (elapsed a n) full s y (Ioc s t) cs x v ↔
      moves (3/4) n full (a+s) y (Ioc (a+s) (a+t)) cs x v :=
  and_congr (exists_congr fun q =>
    (Cell.resume_routes hn a (Cell.marks full)).2 ⟨(s,t),hst⟩ y cs x q) Iff.rfl

end TetrominoDeposition.Sh.Upright.A2
