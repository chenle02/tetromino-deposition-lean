/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/GradientBound.lean for the
bar with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.GradientTails
public import TetrominoDeposition.Sh.UprightInverse.RuleClosure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

universe u

attribute [local instance] wordSpace wordDiscrete

section Fixed

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ κ : ℝ} {b : ℝ → ℝ}

/-- The chosen paths, read without the coin, give one step of the chain. -/
lemma step_of_chosen
    (hc : SignedRules.{u} (fun t dir p => pick (κ * b t) t dir p.1) v b C c t₀)
    (h : Clocks P N) {s : Time} (hs : t₀ ≤ (s : ℝ)) :
    Step P N (pick (κ * b s) s true) s 1 v (b s) c C ∧
      Step P N (pick (κ * b s) s false) s (-1) v (b s) c C := by
  set κν := bernoulliMeasure true false unitInterval.half
  have H (y : ℤ) := (hc s hs).2 Ω P N h 0 y
  have back {φ : List ℤ → ℝ} (dir : Bool) (y : ℤ)
      (i : Integrable (fun p : Ω × Bool =>
        φ (pick (κ * b s) s dir (anchorSlab (N p.1) 0 s y))) (P.prod κν)) :
      Integrable (fun ω => φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))) P ∧
        ∫ p : Ω × Bool, φ (pick (κ * b s) s dir (anchorSlab (N p.1) 0 s y)) ∂P.prod κν =
          ∫ ω, φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y)) ∂P := by
    refine ⟨?_, ?_⟩
    · exact i.of_comp_fst (IsProbabilityMeasure.ne_zero κν)
    · rw [integral_fun_fst (μ := P) (ν := κν)
        (fun ω => φ (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))), probReal_univ, one_smul]
  have sums (dir : Bool) (y : ℤ) := back (φ := fun w => (w.sum : ℝ)) dir y ((H y).2.1 dir)
  have exps (dir : Bool) (y : ℤ) :=
    back (φ := fun w => Real.exp (c * cost (b s) v s w)) dir y ((H y).2.2.2.2 dir).1
  have ends (dir : Bool) (y : ℤ) :
      ∫ ω, Real.exp (c * cost (b s) v s (pick (κ * b s) s dir (anchorSlab (N ω) 0 s y))) ∂P ≤ C :=
    (exps dir y).2.symm.trans_le ((H y).2.2.2.2 dir).2
  refine ⟨⟨pick_measurable _ _ _, fun y => (exps true y).1, ends true, fun y => (sums true y).1,
    fun y => ?_⟩, ⟨pick_measurable _ _ _, fun y => (exps false y).1, ends false,
    fun y => (sums false y).1, fun y => ?_⟩⟩
  · simp only [one_mul]
    exact (H y).2.2.1.trans_eq (sums true y).2
  · rw [integral_const_mul]
    have := (sums false y).2.symm.trans_le (H y).2.2.2.1
    linarith

end Fixed

lemma steering {g b : ℝ → ℝ} (hb : PhysicalScaleProps g b)
    {C c t₀ κ : ℝ} (hC : 0 < C) (hc : 0 < c) (ht : 0 < t₀) (hκ : 0 ≤ κ)
    (H : SignedRules.{u} (fun t dir p => pick (κ * b t) t dir p.1) (g 0) b C c t₀) :
    Steering.{u} (g 0) b := by
  refine ⟨c,C,t₀,hc,hC,ht,fun t htt => ⟨pick (κ*b t) t, pick_meas _ _, ?_⟩⟩
  intro Ω _ P _ N h
  obtain ⟨pos,neg⟩ := step_of_chosen H h htt
  have cut : ∀ᵐ ω ∂P, (fun i r => N ω i (min r t)) = anchorSlab (N ω) 0 t 0 := by
    filter_upwards [good_ae h] with ω hn
    funext i r
    simp [anchorSlab,(hn.1 i).1]
  have ce : ∀ᵐ ω ∂P, ∀ d, pick (κ*b t) t d (fun i r => N ω i (min r t)) =
      pick (κ*b t) t d (anchorSlab (N ω) 0 t 0) := by
    filter_upwards [cut] with ω hw d using congrArg _ hw
  have hz (d : Bool) : (fun ω => ((pick (κ*b t) t d (fun i r => N ω i (min r t))).sum : ℝ))
      =ᵐ[P] (fun ω => ((pick (κ*b t) t d (anchorSlab (N ω) 0 t 0)).sum : ℝ)) := by
    filter_upwards [ce] with ω hw
    rw [hw d]
  refine ⟨?_, fun d => ?_, ?_, ?_, fun d => ?_⟩
  · rw [ae_all_iff]
    intro d
    filter_upwards [cut,word_moves h (mul_nonneg hκ (hb.1 t (ht.trans_le htt)).le)
      0 t 0 d] with ω he hw
    simpa only [zero_add,he] using hw
  · apply (integrable_congr (hz d)).mpr
    cases d
    · exact neg.sum_int 0
    · exact pos.sum_int 0
  · exact (by simpa only [one_mul] using pos.mean 0 :
      c * b t ^ 2 ≤ _).trans_eq (integral_congr_ae (hz true)).symm
  · have l := neg.mean 0
    rw [integral_const_mul,neg_one_mul,le_neg] at l
    exact (integral_congr_ae (hz false)).trans_le l
  · have e : (fun ω => Real.exp (c * cost (b t) (g 0) t
        (pick (κ*b t) t d (fun i r => N ω i (min r t))))) =ᵐ[P]
        fun ω => Real.exp (c * cost (b t) (g 0) t
          (pick (κ*b t) t d (anchorSlab (N ω) 0 t 0))) := by
      filter_upwards [ce] with ω hw
      rw [hw d]
    refine ⟨(integrable_congr e).mpr ?_, (integral_congr_ae e).trans_le ?_⟩
    · cases d
      · exact neg.exp_int 0
      · exact pos.exp_int 0
    · cases d
      · exact neg.exp_le 0
      · exact pos.exp_le 0

end TetrominoDeposition.Sh.Upright.Inverse

namespace TetrominoDeposition.Sh
open Upright.Inverse
universe u

/-- I9b. The extremal words are determined by the slab clocks. -/
theorem uprightSignedPaths : UprightSignedPaths.{u} := by
  intro I₁ I₂ I₃ z _ _ F g b hs hb ht
  obtain ⟨_,_,_,_,_,_,_,_,_,hC,hc,ht₀,⟨_,hκ,H⟩,_⟩ := chosen_exist
    ⟨anchorLayer,I₁,I₂,I₃,z⟩ UprightScales.flatPathTest F hs hb ht
  exact steering hb hC hc ht₀ hκ H

end TetrominoDeposition.Sh
