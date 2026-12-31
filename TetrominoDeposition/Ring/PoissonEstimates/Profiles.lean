/-
Le Chen. Pass from a regular slice at zero to the full marked word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Prefix
public import TetrominoDeposition.Ring.PoissonEstimates.Moments
public import TetrominoDeposition.Ring.Apart.ExitReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover
open Lift Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} [NeZero L]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

def flat (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits) (t : Time) (ω : Ω) :=
  run (word L (N ω) (M ω) t) 0

lemma statistics [IsProbabilityMeasure P] (hm : MarkedClocks α P N M) (hL : 6 ≤ L)
    (t : Time) : Statistics P (flat L N M t) := by
  obtain ⟨hz,hi⟩ := marked_letters L hm
  have mk := (colourRanks_law L hm).1
  have hl : 3 ≤ L := by omega
  exact statistics_height (wordDynamics hl) (cell_admissible hl α) hz
    (T := fun ω => total (sites L (N ω)) t) mk.eval
    (hi.comp (measurable_pi_apply t) measurable_id)
    (poisson_memLp mk.eval (total_law L hm.1 t))

lemma moment.congr {X Y : Ω → ℝ} {d k K : ℝ}
    (h : moment P X d k K) (he : X =ᵐ[P] Y) : moment P Y d k K := by
  obtain ⟨hx,hf,hv,hu⟩ := h
  have eq : (fun ω => X ω - ∫ ξ, X ξ ∂P) =ᵐ[P] (fun ω => Y ω - ∫ ξ, Y ξ ∂P) := by
    filter_upwards [he] with ω ho
    rw [ho,integral_congr_ae he]
  refine ⟨hx.ae_eq he,hf.ae_eq eq,?_,?_⟩
  · rw [← variance_congr he]
    exact hv
  · unfold lpNorm
    rw [← eLpNorm_congr_ae eq]
    exact hu

def both (P : Measure Ω) (H : Ω → Surface L) (x y k K : ℝ) : Prop :=
  moment P (fun ω => H ω 0) x k K ∧ moment P (mean ∘ H) y k K

lemma from_slice [IsProbabilityMeasure P] (hm : MarkedClocks α P N M) {t : Time}
    {x y k K : ℝ}
    (h : both P (fun ω => run (sliceWord L (N ω) (M ω) 0 t) 0) x y k K) :
    both P (flat L N M t) x y k K := by
  have eq : (fun ω => run (sliceWord L (N ω) (M ω) 0 t) 0) =ᵐ[P] flat L N M t := by
    filter_upwards [regular_ae hm.1] with ω hn
    rw [Separation.from_zero L hn]
    rfl
  exact ⟨h.1.congr (eq.mono fun _ hw => congrFun hw 0),
    h.2.congr (eq.mono fun _ hw => congrArg mean hw)⟩

end TetrominoDeposition.Ring.PoissonEstimates
