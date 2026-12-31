/-
Le Chen. Converting flat deficits to first absolute centred moments. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {p r : ℝ}

lemma flat_deficit_short (h : LineInput.{v}) (p : ℝ) :
    p*X.speed 0 - X.mean p 0 ≤ ∫ ω, X.shortfall 0 p ω ∂X.law := by
  have hi := X.score_integrable h 0 p 0 0
  have he : (∫ ω, p*X.speed 0 - X.score 0 p 0 0 ω ∂X.law) = p*X.speed 0 - X.mean p 0 := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    rfl
  rw [← he]
  exact integral_mono ((integrable_const _).sub hi) (X.flat_shortfall_integrable h p)
    fun _ => le_max_left _ _

/-- A test level b can fall below the mean by at most d. -/
lemma flat_fluct_level (h : LineInput.{v}) {b d : ℝ} (hd : 0 ≤ d) (hb : X.mean p 0 ≤ b+d) :
    X.fluct p 0 ≤ 2*(∫ ω, max (b-X.score 0 p 0 0 ω) 0 ∂X.law) + 2*d := by
  have hi := X.score_integrable h 0 p 0 0
  have hc : Integrable (fun ω => X.score 0 p 0 0 ω-X.mean p 0) X.law :=
    hi.sub (integrable_const _)
  have hz : (∫ ω, X.score 0 p 0 0 ω-X.mean p 0 ∂X.law) = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have ht : Integrable (fun ω => 2*max (b-X.score 0 p 0 0 ω) 0) X.law :=
    ((integrable_const b).sub hi).pos_part.const_mul 2
  have he : X.fluct p 0 ≤ ∫ ω, 2*max (b-X.score 0 p 0 0 ω) 0 +
      (X.score 0 p 0 0 ω-X.mean p 0) + 2*d ∂X.law := by
    refine integral_mono hc.abs ((ht.add hc).add (integrable_const _)) ?_
    intro ω
    apply abs_le.mpr
    constructor
    · linarith only [hb,le_max_left (b-X.score 0 p 0 0 ω) 0]
    · linarith only [hd,le_max_right (b-X.score 0 p 0 0 ω) 0]
  have ha : Integrable (fun ω => 2*max (b-X.score 0 p 0 0 ω) 0 +
      (X.score 0 p 0 0 ω-X.mean p 0)) X.law := ht.add hc
  rwa [integral_add ha (integrable_const _),integral_add ht hc,hz,add_zero,
    integral_const_mul,integral_const,probReal_univ,one_smul] at he

lemma flat_fluct_short (h : LineInput.{v}) (hb : X.mean p 0 ≤ p*X.speed 0) :
    X.fluct p 0 ≤ 2*(∫ ω, X.shortfall 0 p ω ∂X.law) := by
  simpa only [shortfall,mul_zero,add_zero] using
    flat_fluct_level h (le_refl 0) (hb.trans_eq (add_zero _).symm)

lemma flat_mean_iter (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (n : ℕ) : n*X.mean p 0 + X.mean r 0 ≤ X.mean (n*p+r) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show ((n:ℝ)+1)*p+r = p+(n*p+r) by ring,
      show ((n:ℝ)+1)*X.mean p 0 + X.mean r 0 =
        X.mean p 0 + (n*X.mean p 0 + X.mean r 0) by ring]
    exact (add_le_add le_rfl ih).trans (flat_mean_add h hk hp (by positivity))

lemma flat_fluct_join (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (X.score 0 t 0 0) 2 X.law) (n : ℕ) :
    X.fluct (n*p+r) 0 ≤
      2*Real.sqrt (n*Var[X.score 0 p 0 0; X.law]+Var[X.score 0 r 0 0; X.law]) +
      2*(X.mean (n*p+r) 0 - (n*X.mean p 0 + X.mean r 0)) := by
  let b := n*X.mean p 0 + X.mean r 0
  let f := fun ω => max (b-X.score 0 (n*p+r) 0 0 ω) 0
  have hf : MemLp f 2 X.law := ((memLp_const b).sub (h₂ (n*p+r) (by positivity))).pos_part
  have hv := variance_nonneg f X.law
  rw [variance_eq_sub hf,sub_nonneg] at hv
  have ht := Real.le_sqrt_of_sq_le (hv.trans (flat_join_iter h hk hp hr h₂ n))
  have hm := sub_nonneg.mpr (flat_mean_iter h hk hp hr n)
  exact (flat_fluct_level h hm (add_sub_cancel _ _).symm.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left ht zero_le_two) le_rfl)

end TetrominoDeposition.Ages.Diagram
