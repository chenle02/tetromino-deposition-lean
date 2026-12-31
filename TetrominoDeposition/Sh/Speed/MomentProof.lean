/- Le Chen. General jars. K2b3. Compare at shifted duration and centre, following
Cell.CentreDuration. As in the passage-time arguments of D. J. Aldous, Weak Concentration for First
Passage Percolation Times on Graphs and General Increasing Set-valued Processes (2016), and T.
Sudijono, A Linear Variance Bound for Ballistic Deposition (2026), we bound the jumps of a
conditional mean. As we reveal more clock rings, less time remains until the fixed end time. -/
module

public import TetrominoDeposition.Sh.Speed.MomentGrowth

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

namespace Moment

variable {D : ℝ}

omit [IsProbabilityMeasure P] in
lemma mean_duration (hc : Control μ P N M u D) (hd : 1 ≤ D) (z : ℤ)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let m := mean P N M u (fun f => f z)
    m t - m s ≤ 4 * D * (t-s) := by
  have hf := site_readout z
  have hm := (hc.formula hf).1
  intro m
  refine slope_duration (f':=fun x => generator μ u {z} (fun G =>
    mean P N M u G x) (fun f => f z)) hm.1 (fun x hx => (hm.2 x hx).2) ?_ hs hst
  intro x hx
  have hg := Barrier.gen_le (A:={z}) (u:=u) (F:=fun f => f z)
    (E:=fun G => mean P N M u G x) (c:=D) μ
    (fun p => (hc.gain hf p x hx).2)
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hd))
  have ha := Barrier.anchor_card {z}
  simp only [Finset.card_singleton,mul_one] at ha
  exact_mod_cast ha

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma enlarge (hc : Control μ P N M u D) (hd : 1 ≤ D) :
    Control μ P N M u (4*D) := by
  refine ⟨hc.stable,hc.formula,?_⟩
  intro A F hf p t ht
  have hg := hc.gain hf p t ht
  exact ⟨hg.1,hg.2.trans (by linarith)⟩

lemma centred (h : Inputs μ P N M) (hc : Control μ P N M u D) (hd : 1 ≤ D)
    (z : ℤ) (t : Time) (hθ : |θ| ≤ 1/(2*(4*D))) :
    let X := scoreFromZero N M .output u z t
    let Y := fun ω => Real.exp (θ * (X ω - ∫ η, X η ∂P))
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ Real.exp ((4*D)^2 * θ^2 * t) := by
  have h4 : 1 ≤ 4 * D := by linarith
  have hp := (rescale_pos h4 hθ).2
  let m := mean P N M u (fun f => f z)
  let a := 1 + 4 * D * θ
  have hb := moment_comparison h (enlarge hc hd) h4 (site_readout z) hθ t.coe_nonneg
  have hm := shifted_mean (m:=m) (fun hx hy => mean_duration hc hd z hx hy)
    (zero_le_one.trans h4) hp t.coe_nonneg
  change mean P N M u (expRead θ (fun f => f z)) t ≤ Real.exp (θ * m (a * t)) at hb
  have hzero : m t = ∫ ω, scoreFromZero N M .output u z t ω ∂P := by
    simp only [m, mean, profile, Real.toNNReal_coe]
  rw [hzero] at hm
  simp only [mean, expRead, profile, Real.toNNReal_coe] at hb
  exact centre_exp (score_exp_int h .output u z t θ) hb hm

end Moment

universe w

theorem momentsFromGenerator : MomentsFromGenerator.{w} := by
  intro hl hg μ _ hc U hU
  obtain ⟨D,hd,hgain⟩ := hl.2 μ hc U hU
  refine ⟨4 * D, by linarith, ?_⟩
  intro Ω _ P _ N M h u hu z t θ hθ
  have control : Moment.Control μ P N M u D :=
    ⟨fun hf => hl.1 u _ _ hf, fun hf => hg hl.1 μ Ω P N M h u _ _ hf,
      fun hf p => (hgain u hu _ _ hf p).2 Ω P N M h⟩
  exact Moment.centred h control hd z t hθ

end TetrominoDeposition.Sh.Speed
