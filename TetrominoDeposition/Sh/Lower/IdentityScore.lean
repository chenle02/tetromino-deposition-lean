/-
Le Chen. The unit reward makes the flat score the length of an actual word. The
one-cell search supplies all needed moments. Book, Chapter 20. The translation argument
specializes the U2 flow as in Sh.Duration.GradientShift.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Stop
public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.Sites
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Lower

open Graphical

private lemma flat_run {n : Counts} (hn : good n) (t : Time) (j : ℤ) :
    run 1 n full 0 0 t j = score 1 n full j (Cell.initialWindow t) .output 0 := by
  simpa only [Cell.initialWindow, zero_mul, sub_zero,
    show (fun _ : ℤ => (0:ℝ)) = (0 : Profile ℝ) from rfl] using
      incoming (ρ := 1) hn full j (Cell.initialWindow t) 0

/-- The length witnessing integrality is also seen in the depth search. -/
lemma score_word {n : Counts} (hn : good n) (t : Time) (j : ℤ) :
    ∃ k : ℕ, score 1 n full j (Cell.initialWindow t) .output 0 = k ∧
      Cell.seek .output n {0} {-1,0,1} 0 t j k := by
  obtain ⟨x,v,cs,⟨⟨r,hr⟩,hv⟩,he⟩ :=
    (run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := j) hn 0).1
  refine ⟨cs.length,?_,?_⟩
  · rw [← flat_run hn, he, Pi.zero_apply, zero_add, hv, reward]
    ring
  · exact (((Cell.twoSearches.{0}.1 n (Cell.marks full) 0 t j cs x r hr).2.2
      .output).2 full rfl).1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma score_law (hN : Clocks P N) (t : Time) (i : ℤ) :
    IdentDistrib (anchorScore N t 0 i) (anchorScore N t 0 0) P P := by
  have hc : IdentDistrib (fun ω => shift i (N ω)) N P P :=
    Cell.independent_family (hN.2.2.1.precomp (g := fun j => j+i)
      (fun _ _ => add_right_cancel)) hN.2.2.1 (fun _ => hN.1.eval)
      (fun _ => hN.1.eval) (fun j => Cell.site_law hN hN (j+i) j)
  have hm : Measurable (fun n : Counts => run 1 n full 0 0 t 0) := by
    obtain ⟨f,hf,he⟩ := Sh.causal 1 0 t 0
    simp only [run, he]
    exact hf.comp (((measurable_stopped t).comp
      (measurable_id.prodMk (measurable_const (a := Cell.marks full)))).prodMk
      (measurable_const (a := (0 : Profile ℝ))))
  have h := hc.comp hm
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [(depth_and_good hN).2] with ω hω
    have he : run 1 (shift i (N ω)) full 0 0 t 0 = run 1 (N ω) full 0 0 t (0+i) :=
      congrFun (translate_flow (reads_step 1) hω (Cell.marks full) i 0 0 t) 0
    rw [zero_add] at he
    exact he.trans (flat_run hω t i)
  · filter_upwards [(depth_and_good hN).2] with ω hω
    exact flat_run hω t 0

lemma score_memLp (hN : Clocks P N) (t : Time) (i : ℤ) :
    MemLp (anchorScore N t 0 i) 2 P := by
  have hs := Cell.twoSearches.2 Ω P N hN
  have hd := (hs.1 .output {0} {-1,0,1} 0 t bot_le i).2.2
  let D := fun ω => (Cell.extent (Cell.seek .output (N ω) {0} {-1,0,1} 0 t i) : ℝ)
  have hD : MemLp D 2 P :=
    (memLp_two_iff_integrable_sq hd.1.aestronglyMeasurable).mpr
      (integrable_pow_of_integrable_exp_mul one_ne_zero
        (hd.2.2 1).1 (hd.2.2 (-1)).1 2)
  refine hD.mono' (score_law hN t i).aemeasurable_fst.aestronglyMeasurable ?_
  filter_upwards [hs.2] with ω hω
  obtain ⟨k,hk,hseek⟩ := score_word hω.1 t i
  change ‖score 1 (N ω) full i (Cell.initialWindow t) .output 0‖ ≤ D ω
  rw [hk, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  exact Nat.cast_le.mpr ((hω.2.1 .output {0} {-1,0,1} 0 t bot_le i k).mp hseek)

end TetrominoDeposition.Sh.Lower
