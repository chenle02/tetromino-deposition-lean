/-
Le Chen. Shifting the anchor flow with an arbitrary initial profile and shifting the
flat score in law. Book, Chapter 20 (E:sh-variance-3 and its use for V3).
-/
module

public import TetrominoDeposition.Sh.Duration.Flat
public import TetrominoDeposition.Sh.AnchorEquilibriumTarget
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Stop
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Cell.Sites
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical Ages

variable {n : Counts}

/-- The displacement of the maximizing path may change only the chosen
word. Subtracting a constant shifts all offers by that constant. -/
lemma run_sub (hn : good n) (t : Time) (p : Profile ℝ) (c : ℝ) (j : ℤ) :
    run 1 n full 0 (fun x => p x - c) t j = run 1 n full 0 p t j - c := by
  have h := run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := j) hn p
  have k := run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := j) hn (fun x => p x - c)
  apply le_antisymm
  · obtain ⟨x,v,cs,hx,e⟩ := k.1
    have a : p x + v ≤ run 1 n full 0 p t j := h.2 ⟨x,v,cs,hx,rfl⟩
    rw [e]
    linarith
  · obtain ⟨x,v,cs,hx,e⟩ := h.1
    have a : p x - c + v ≤ run 1 n full 0 (fun x => p x - c) t j :=
      k.2 ⟨x,v,cs,hx,rfl⟩
    rw [e]
    linarith

lemma run_translate (hn : good n) (t : Time) (p : Profile ℝ) (d j : ℤ) :
    run 1 (shift d n) full 0 (shift d p) t j = run 1 n full 0 p t (j+d) := by
  exact congrFun (translate_flow (reads_step 1) hn (Cell.marks full) d 0 p t) j

lemma run_repin (hn : good n) (t : Time) (p : Profile ℝ) (d j : ℤ) :
    run 1 (shift d n) full 0 (repin (shift d p)) t j =
      run 1 n full 0 p t (j+d) - p d := by
  have er : repin (shift d p) = shift d (fun i => p i - p d) := by
    funext i
    simp only [repin, shift, zero_add]
  rw [er, run_translate hn, run_sub hn]

lemma run_meas (t : Time) (j : ℤ) :
    Measurable (fun q : Profile ℝ × Counts => run 1 q.2 full 0 q.1 t j) := by
  obtain ⟨f,hf,he⟩ := Sh.causal 1 0 t j
  simp only [run, he]
  exact hf.comp (((measurable_stopped t).comp
    (measurable_snd.prodMk (measurable_const (a := Cell.marks full)))).prodMk measurable_fst)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma clock_translate (hN : Clocks P N) (d : ℤ) :
    IdentDistrib (fun ω => shift d (N ω)) N P P := by
  exact Cell.independent_family (hN.2.2.1.precomp (g := fun i => i+d)
    (fun _ _ => add_right_cancel)) hN.2.2.1 (fun _ => hN.1.eval)
    (fun _ => hN.1.eval) (fun i => Cell.site_law hN hN (i+d) i)

lemma flat_identDistrib (hN : Clocks P N) (t : Time) (d j : ℤ) :
    IdentDistrib (anchorScore N t 0 (j+d)) (anchorScore N t 0 j) P P := by
  have hm : Measurable (fun n : Counts => run 1 n full 0 0 t j) :=
    (run_meas t j).comp ((measurable_const (a := (0 : Profile ℝ))).prodMk measurable_id)
  have h := (clock_translate hN d).comp hm
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [(depth_and_good hN).2] with ω hω
    exact (run_translate hω t 0 d j).trans (run_eq_score hω t (j+d))
  · filter_upwards [(depth_and_good hN).2] with ω hω
    exact run_eq_score hω t j

end TetrominoDeposition.Sh.Duration
