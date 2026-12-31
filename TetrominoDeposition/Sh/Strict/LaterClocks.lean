/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). The clocks resumed at a fixed time are
clocks. So each estimate for all clocks holds for the recent part of a run. The proof follows
`Mix.ZeroExclude.move_clocks` without the noise. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Restart
public import TetrominoDeposition.Mix.ZeroExclude.Law

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell Equilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

theorem later_clocks (h : Clocks P N) (a : Time) : Clocks P (fun ω => Equilibrium.later a (N ω)) := by
  obtain ⟨mN, path, ind, inc, law⟩ := h
  have ev (i : ℤ) (u : Time) : Measurable fun v : Counts => v i u :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have cN : Measurable (Equilibrium.later a) := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (ev _ _).sub (ev _ _)
  have sub (i : ℤ) {s t : Time} (hst : s ≤ t) : (fun ω => N ω i (a+t) - N ω i (a+s)) =ᵐ[P]
      fun ω => Equilibrium.later a (N ω) i t - Equilibrium.later a (N ω) i s := by
    filter_upwards [path] with ω hω
    have h1 := (hω i).2.1 (le_self_add : a ≤ a + s)
    have h2 := (hω i).2.1 ((add_le_add_iff_left a).mpr hst)
    change _ = (N ω i (a+t) - N ω i a) - (N ω i (a+s) - N ω i a)
    omega
  refine ⟨cN.comp mN, ?_, ?_, ?_, ?_⟩
  · filter_upwards [path] with ω hω i
    refine ⟨by simp [Equilibrium.later, resumeAt], fun u v huv => ?_, ?_⟩
    · exact Nat.sub_le_sub_right ((hω i).2.1 ((add_le_add_iff_left a).mpr huv)) _
    · exact (Mix.ZeroExclude.cadlag_move (hω i).2.2 a).continuous_comp
        (continuous_of_discreteTopology (f := fun k : ℕ => k - N ω i a))
  · exact ind.comp (fun _ (v : Time → ℕ) u => v (a + u) - v a) fun _ =>
      Measurable.of_eval fun u => (measurable_pi_apply _).sub (measurable_pi_apply _)
  · intro i m τ hτ
    exact (inc i m (fun j => a + τ j) (fun _ _ h => (add_le_add_iff_left a).mpr (hτ h))).congr
      fun j => sub i (hτ (Fin.castSucc_le_succ j))
  · intro i s t hst
    have := law i (a+s) (a+t) ((add_le_add_iff_left a).mpr hst)
    rw [add_tsub_add_eq_tsub_left] at this
    exact this.congr (sub i hst).symm

end TetrominoDeposition.Sh.Strict
