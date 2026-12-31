/-
Le Chen. I4b, following SQ1 Q5d(c). Stationary input and short times. Adapted from this
project’s Ages modules, Stationary, GapSetup. Adapted from Sh/Decay/NoRow/Stationary.lean for
the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma physical_real (X : Diagram Ω) {t : ℝ} (ht : 0 ≤ t) :
    (X.physical t : ℝ) = t := Real.coe_toNNReal t ht

lemma physical_coe (X : Diagram Ω) (t : Time) : X.physical t = t := Real.toNNReal_coe

lemma physical_one (X : Diagram Ω) {t : ℝ} (ht : 1 ≤ t) : 1 ≤ X.physical t := by
  rw [← NNReal.coe_le_coe,NNReal.coe_one,physical_real X (zero_le_one.trans ht)]
  exact ht

lemma centered (h : Upright.Equilibrium.Attains.{v} 0 ν) (i : ℤ) : (∫ p, p i ∂ν) = 0 := by
  obtain ⟨hp,_,hs,hi,ht,_⟩ := h
  let m := fun j : ℤ => ∫ p, p j ∂ν
  have ha (x y : ℤ) : m (x+y) = m x + m y := by
    have he := (hs y).integral_comp (hi x).aestronglyMeasurable
    change (∫ p, p (x+y) - p (0+y) ∂ν) = m x at he
    rw [zero_add,integral_sub (hi _) (hi _)] at he
    exact sub_eq_iff_eq_add.mp he
  have hz : m 0 = 0 := by simpa using (ha 0 0).symm
  have hn (n : ℕ) : m n = (n:ℝ)*m 1 := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [Nat.cast_succ,ha,ih,Nat.cast_succ]; ring
  have hm : m 1 = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
    simp only [sub_zero]
    refine le_trans ?_ (abs_integral_le_integral_abs)
    rw [integral_div]
    change |m 1| ≤ |m n / (n:ℝ)|
    rw [hn,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  change m i = 0
  rcases i with n | n
  · rw [show Int.ofNat n = (n:ℤ) by rfl,hn,hm,mul_zero]
  have hh := ha (Int.negSucc n) (↑(n+1:ℕ))
  rw [show Int.negSucc n + ↑(n+1:ℕ) = 0 by omega,hz,hn,hm,mul_zero,add_zero] at hh
  exact hh.symm

lemma invariant (X : Diagram Ω) (h : Upright.Equilibrium.Attains.{v} 0 ν) (hg : Upright.Equilibrium.Gain.{v} (X.speed 0) ν) :
    X.Invariant ν := by
  let := h.1
  refine ⟨fun i => ⟨h.2.2.2.1 i,centered h i,h.2.2.1 i⟩,fun t ht =>
    ⟨h.2.2.2.2.2 Ω X.law X.N X.clocks _,fun i => ?_⟩⟩
  obtain ⟨hi,he⟩ := hg Ω X.law X.N X.clocks (X.physical t) i
  rw [X.physical_real ht] at he
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold current evolve
  rw [integral_sub hi (integrable_const _),he,integral_const,probReal_univ,one_smul,sub_self]

lemma short_bound (X : Diagram Ω) (h : Upright.Equilibrium.Attains.{v} 0 ν) (hg : Upright.Equilibrium.Gain.{v} (X.speed 0) ν)
    (hk : X.KernelInput) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ z, |X.current t 0 z| ∂ν.prod X.law) ≤ 2*|X.speed 0| := by
  let := h.1
  let f := fun z : Profile ℝ × Ω => X.evolve t z.1 z.2 0 - z.1 0
  have hi : Integrable f (ν.prod X.law) := (hg Ω X.law X.N X.clocks (X.physical t) 0).1
  have he : (∫ z, f z ∂ν.prod X.law) = (X.physical t : ℝ)*X.speed 0 :=
    (hg Ω X.law X.N X.clocks (X.physical t) 0).2
  rw [X.physical_real ht.1] at he
  refine (integral_mono_ae (((X.invariant h hg).2 t ht.1).2 0).1.abs
    (hi.add (integrable_const |t*X.speed 0|)) ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hk.regular] with z hz
    have hb : (0:WithBot ℝ) ≤ best (3/4) (X.N z.2) full 0 (X.physical t) 0 0 :=
      best_self (by constructor <;> norm_num) hz.1 bot_le
    obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℝ)).trans_le hb))
    have he' := (UprightScales.run_best (3/4) full hz.1 (s := 0) (t := X.physical t) bot_le z.1 0).1 0 q hq.symm
    rw [← hq,← WithBot.coe_zero,WithBot.coe_le_coe] at hb
    have hf : 0 ≤ f z := sub_nonneg.mpr ((le_add_of_nonneg_right hb).trans he')
    exact (abs_sub (f z) _).trans_eq (congrArg (· + _) (abs_of_nonneg hf))
  · simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const _),he,integral_const,probReal_univ,one_smul]
    have ht' : |t*X.speed 0| ≤ |X.speed 0| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
    linarith only [ht',le_abs_self (t*X.speed 0)]

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
