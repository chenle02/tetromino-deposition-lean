/-
Le Chen. I4a, following SQ1 Q4. Flat packing for Chapter 20. Adapted from this project's
Ages/FlatJoinMean, Ages/FlatJoin and Ages/FlatFluct, replacing the single-cell join with the
independent Q0 anchor-field join. Adapted from Sh/Scales/FlatPacking.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.JoinFlat
public import TetrominoDeposition.Ages.FlatJoinSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

namespace Packing

open Ages.Diagram (flat_join_square flat_positive_square)

variable {p r : ℝ}

def F (N : Ω → Counts) (p : ℝ) := Upright.field N p.toNNReal 0 0

def mean (P : Measure Ω) (N : Ω → Counts) (p : ℝ) := ∫ ω, F N p ω ∂P

def mad (P : Measure Ω) (N : Ω → Counts) (p : ℝ) := ∫ ω, |F N p ω - mean P N p| ∂P

def loss (v : ℝ) (N : Ω → Counts) (p : ℝ) (ω : Ω) := max (p*v - F N p ω) 0

lemma integrable_F (q : AnchorLayer.{u}) (hn : Clocks P N) (p : ℝ) :
    Integrable (F N p) P := (flat_two q hn _).integrable (by norm_num)

lemma flat_join (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ U V : Ω → ℝ, IdentDistrib U (F N p) P P ∧ IdentDistrib V (F N r) P P ∧
      IndepFun U V P ∧ ∀ᵐ ω ∂P, U ω + V ω ≤ F N (p+r) ω := by
  unfold F
  rw [Real.toNNReal_add hp hr]
  exact join_flat q hn _ _

lemma flat_mean_add (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    mean P N p + mean P N r ≤ mean P N (p+r) := by
  obtain ⟨U,V,hu,hv,_,hs⟩ := flat_join q hn hp hr
  have hi := hu.integrable_iff.mpr (integrable_F q hn p)
  have hj := hv.integrable_iff.mpr (integrable_F q hn r)
  unfold mean
  rw [← hu.integral_eq,← hv.integral_eq,← integral_add hi hj]
  exact integral_mono_ae (hi.add hj) (integrable_F q hn (p+r)) hs

lemma flat_shortfall_integrable (v : ℝ) (q : AnchorLayer.{u}) (hn : Clocks P N) (p : ℝ) :
    Integrable (loss v N p) P :=
  ((integrable_const (p*v)).sub (integrable_F q hn p)).pos_part

lemma flat_shortfall_add (v : ℝ) (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (∫ ω, loss v N (p+r) ω ∂P) ≤
      (∫ ω, loss v N p ω ∂P) + (∫ ω, loss v N r ω ∂P) := by
  obtain ⟨U,V,hu,hv,_,hs⟩ := flat_join q hn hp hr
  let f (p x : ℝ) := max (p*v - x) 0
  have hm (p : ℝ) : Measurable (f p) :=
    (measurable_const.sub measurable_id).max measurable_const
  have hl₁ := hu.comp (hm p)
  have hl₂ := hv.comp (hm r)
  have hi := hl₁.integrable_iff.mpr (flat_shortfall_integrable v q hn p)
  have hj := hl₂.integrable_iff.mpr (flat_shortfall_integrable v q hn r)
  refine le_trans (integral_mono_ae (flat_shortfall_integrable v q hn (p+r)) (hi.add hj) ?_) ?_
  · filter_upwards [hs] with ω hω
    change max ((p+r)*v - F N (p+r) ω) 0 ≤
      max (p*v - U ω) 0 + max (r*v - V ω) 0
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact le_trans (by linarith only [hω])
      (add_le_add (le_max_left (p*v - U ω) 0) (le_max_left (r*v - V ω) 0))
  rw [integral_add' hi hj,hl₁.integral_eq,hl₂.integral_eq]
  exact le_rfl

lemma flat_join_step (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (F N t) 2 P) (b : ℝ) :
    (∫ ω, max (mean P N p + b - F N (p+r) ω) 0 ^ 2 ∂P) ≤
      Var[F N p; P] + ∫ ω, max (b - F N r ω) 0 ^ 2 ∂P := by
  obtain ⟨U,V,hu,hv,hi,hs⟩ := flat_join q hn hp hr
  have hm : (∫ ω, U ω ∂P) = mean P N p := hu.integral_eq
  have h₁ : Measurable (fun x : ℝ => (x-mean P N p)^2) :=
    (measurable_id.sub measurable_const).pow_const _
  have h₃ : Measurable (fun x : ℝ => max (b-x) 0 ^ 2) :=
    ((measurable_const.sub measurable_id).max measurable_const).pow_const _
  rw [variance_eq_integral hu.aemeasurable_snd]
  refine (flat_join_square (hu.memLp_iff.mpr (h₂ p hp)) (hv.memLp_iff.mpr (h₂ r hr))
    (h₂ _ (add_nonneg hp hr)) hi hm hs b).trans_eq ?_
  exact congrArg₂ (· + ·) (hu.comp h₁).integral_eq (hv.comp h₃).integral_eq

/-- The square of the positive deficit from the sum of the means costs
at most the sum of the variances. The remainder may be zero. -/
lemma flat_join_iter (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (F N t) 2 P) (n : ℕ) :
    (∫ ω, max (n*mean P N p + mean P N r - F N (n*p+r) ω) 0 ^ 2 ∂P) ≤
      n * Var[F N p; P] + Var[F N r; P] := by
  induction n with
  | zero =>
    have hv := h₂ r hr
    simp only [Nat.cast_zero,zero_mul,zero_add]
    rw [variance_eq_integral hv.aestronglyMeasurable.aemeasurable]
    have hm : MemLp (fun _ : Ω => mean P N r) 2 P := memLp_const _
    refine integral_mono (hm.sub hv).pos_part.integrable_sq (hv.sub hm).integrable_sq ?_
    intro ω
    exact (flat_positive_square le_rfl).trans_eq (sub_sq_comm _ _)
  | succ n ih =>
    rw [Nat.cast_succ,show ((n:ℝ)+1)*p+r = p+(n*p+r) by ring,
      show ((n:ℝ)+1)*mean P N p + mean P N r =
        mean P N p + (n*mean P N p + mean P N r) by ring]
    refine (flat_join_step q hn hp (by positivity) h₂ _).trans
      ((add_le_add le_rfl ih).trans_eq ?_)
    ring

lemma flat_deficit_short (v : ℝ) (q : AnchorLayer.{u}) (hn : Clocks P N) (p : ℝ) :
    p*v - mean P N p ≤ ∫ ω, loss v N p ω ∂P := by
  have hi := integrable_F q hn p
  have he : (∫ ω, p*v - F N p ω ∂P) = p*v - mean P N p := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    rfl
  rw [← he]
  exact integral_mono ((integrable_const _).sub hi) (flat_shortfall_integrable v q hn p)
    fun _ => le_max_left _ _

/-- A test level b can fall below the mean by at most d. -/
lemma flat_fluct_level (q : AnchorLayer.{u}) (hn : Clocks P N) {b d : ℝ} (hd : 0 ≤ d) (hb : mean P N p ≤ b+d) :
    mad P N p ≤ 2*(∫ ω, max (b-F N p ω) 0 ∂P) + 2*d := by
  have hi := integrable_F q hn p
  have hc : Integrable (fun ω => F N p ω-mean P N p) P :=
    hi.sub (integrable_const _)
  have hz : (∫ ω, F N p ω-mean P N p ∂P) = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have ht : Integrable (fun ω => 2*max (b-F N p ω) 0) P :=
    ((integrable_const b).sub hi).pos_part.const_mul 2
  have he : mad P N p ≤ ∫ ω, 2*max (b-F N p ω) 0 +
      (F N p ω-mean P N p) + 2*d ∂P := by
    refine integral_mono hc.abs ((ht.add hc).add (integrable_const _)) ?_
    intro ω
    apply abs_le.mpr
    constructor
    · linarith only [hb,le_max_left (b-F N p ω) 0]
    · linarith only [hd,le_max_right (b-F N p ω) 0]
  have ha : Integrable (fun ω => 2*max (b-F N p ω) 0 +
      (F N p ω-mean P N p)) P := ht.add hc
  rwa [integral_add ha (integrable_const _),integral_add ht hc,hz,add_zero,
    integral_const_mul,integral_const,probReal_univ,one_smul] at he

lemma flat_fluct_short (v : ℝ) (q : AnchorLayer.{u}) (hn : Clocks P N) (hb : mean P N p ≤ p*v) :
    mad P N p ≤ 2*(∫ ω, loss v N p ω ∂P) := by
  simpa only [loss,mul_zero,add_zero] using
    flat_fluct_level q hn (le_refl 0) (hb.trans_eq (add_zero _).symm)

lemma flat_mean_iter (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (n : ℕ) : n*mean P N p + mean P N r ≤ mean P N (n*p+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show ((n:ℝ)+1)*p+r = p+(n*p+r) by ring,
      show ((n:ℝ)+1)*mean P N p + mean P N r =
        mean P N p + (n*mean P N p + mean P N r) by ring]
    exact (add_le_add le_rfl ih).trans (flat_mean_add q hn hp (by positivity))

lemma flat_fluct_join (q : AnchorLayer.{u}) (hn : Clocks P N) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (F N t) 2 P) (n : ℕ) :
    mad P N (n*p+r) ≤
      2*Real.sqrt (n*Var[F N p; P]+Var[F N r; P]) +
      2*(mean P N (n*p+r) - (n*mean P N p + mean P N r)) := by
  let b := n*mean P N p + mean P N r
  let f := fun ω => max (b-F N (n*p+r) ω) 0
  have hf : MemLp f 2 P := ((memLp_const b).sub (h₂ (n*p+r) (by positivity))).pos_part
  have hv := variance_nonneg f P
  rw [variance_eq_sub hf,sub_nonneg] at hv
  have ht := Real.le_sqrt_of_sq_le (hv.trans (flat_join_iter q hn hp hr h₂ n))
  have hm := sub_nonneg.mpr (flat_mean_iter q hn hp hr n)
  exact (flat_fluct_level q hn hm (add_sub_cancel _ _).symm.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left ht zero_le_two) le_rfl)

end Packing

end TetrominoDeposition.Sh.UprightScales
