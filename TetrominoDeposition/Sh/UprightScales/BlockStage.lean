/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. A single admissible horizon and its shorter
durations. Book, Chapter 20. Adapted from Sh/Scales/BlockStage.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockSpeed
public import TetrominoDeposition.Sh.UprightScales.TerminalTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {C c : ℝ}

structure Stage (C c : ℝ) where
  I : Inputs.{u}
  g : ℝ → ℝ
  L : Time → ℝ
  ν : Measure (Profile ℝ)
  V : Model.{u} g L ν
  A : Time → ℝ
  f : Time → ℝ
  cap : ℝ
  E : Regular g L A f cap
  T : Time
  K : ℝ
  hK : 1 ≤ K
  adm : Admissible.{u} g A cap T K
  aux : ∀ r ∈ Icc 1 T,
    let D := budget A T K r
    let l := localSlope g cap r D
    Tails.{u} (g 0) r D l C c ∧
      ∃ τ : Time, (τ : ℝ) ≤ C * (r+D) ∧ Connect.{u} (g 0) τ D (D/l) C

namespace Stage

variable (X : Stage.{u} C c)

def D := budget X.A X.T X.K
def l (r : Time) := localSlope X.g X.cap r (X.D r)
def w (r : Time) := X.D r / X.l r
def v := X.g 0
def active (r : Time) := r ∈ Icc 1 X.T

variable {X} (hr : X.active r)
include hr

lemma one : 1 ≤ X.D r := budget_one X.E.2.1 X.hK hr
lemma pos : 0 < X.D r := zero_lt_one.trans_le (one hr)
lemma real_one : (1:ℝ) ≤ r := by exact_mod_cast hr.1
lemma real_pos : (0:ℝ) < r := zero_lt_one.trans_le (real_one hr)
lemma slope : 0 < X.l r :=
  (lt_min X.E.1.1 (div_pos (pos hr) (real_pos hr))).trans_le
    (cutoff_lower X.V.lip X.E.1.1 (real_pos hr) (pos hr))
lemma width : 0 < X.w r := div_pos (pos hr) (slope hr)
lemma large : X.K ≤ X.D r :=
  (le_mul_of_one_le_right (zero_le_one.trans X.hK) (X.E.2.1 r hr.1).1).trans
    (budget_lower X.E.2.1 (zero_le_one.trans X.hK) hr)
lemma fluct : X.K * X.L r ≤ X.D r := by
  have hm := (X.E.2.1 r hr.1).2.2.1.1
    (mem_image_of_mem _ (show r ∈ Icc 1 r from ⟨hr.1,le_rfl⟩))
  simp only [div_self (real_pos hr).ne',Real.one_rpow,mul_one] at hm
  exact (mul_le_mul_of_nonneg_left (show X.L r ≤ X.A r by linarith only [hm])
    (zero_le_one.trans X.hK)).trans (budget_lower X.E.2.1 (zero_le_one.trans X.hK) hr)
lemma tails : Tails.{u} X.v r (X.D r) (X.l r) C c := (X.aux r hr).1
lemma steer : ∃ τ : Time, (τ : ℝ) ≤ C * (r + X.D r) ∧
    Connect.{u} X.v τ (X.D r) (X.w r) C := (X.aux r hr).2

lemma deficit (H : Clocks P N) : (r:ℝ)*X.v - Upright.Growth.mean P N r 0 ≤ X.D r := by
  have hi := (speed_data X.I X.V H).1 r 0
  have hj := (integrable_const ((r:ℝ)*X.v)).sub hi
  have he := integral_mono hj (hj.sup (integrable_const (0:ℝ))) (fun _ => le_max_left _ _)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at he
  exact he.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (X.adm r hr Ω P N H))

lemma ratio (ht : X.active t) (htr : t ≤ r) :
    X.D r / X.D t = ((r:ℝ)/t)^(1/8:ℝ) ∧ X.w r ≤ ((r:ℝ)/t)*X.w t ∧ X.l r ≤ X.l t := by
  have ha := budget_ratio X.E.2.1 X.hK ht.1 htr hr.2
  have hw := (local_width_ratio X.V.convex X.V.lip X.E.1.1 X.E.2.1 X.hK ht.1 htr hr.2).2
  have h1 := (one_le_div (real_pos ht)).mpr (show (t:ℝ) ≤ r by exact_mod_cast htr)
  have hd : X.D r / X.D t ≤ (r:ℝ)/t := ha.trans_le
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hc : X.D r / r ≤ X.D t / t := by
    rw [div_le_div_iff₀ (real_pos hr) (real_pos ht),mul_comm (X.D t)]
    exact (div_le_div_iff₀ (pos ht) (real_pos ht)).mp hd
  exact ⟨ha,(div_le_iff₀ (width ht)).mp hw,
    (cutoff_order X.V.convex X.V.lip X.E.1.1 (real_pos hr) (real_pos ht) (pos hr) (pos ht) hc).1⟩

end Stage

end TetrominoDeposition.Sh.UprightScales.Mult
