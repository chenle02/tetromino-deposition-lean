/-
Le Chen. The probabilities of the good events. The displacement bound is
used at the age 2n only. The law of the scores does not change with the time and the site, so
one bound serves every window and every end. Book, Chapter 19, proof of L:mix-local.
-/
module

public import TetrominoDeposition.Mix.Restrict.Visit
public import TetrominoDeposition.Mix.Restrict.Rough
public import TetrominoDeposition.Mix.RedrawClosure
public import TetrominoDeposition.Mix.BridgeNoise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (linearProfile)

universe v

/-- The two tails of L:mix-a7 at the horizon T with the scale K, at the site 0. -/
def Tested {S : Type v} [MeasurableSpace S] (X : Diagram S) (c C T K : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → X.law.real (X.excess 0 T (1/K) K 0 T z 0 0) ≤ C * Real.exp (-(c*z)) ∧
    ∀ r : ℝ, 0 ≤ r → r ≤ T →
      X.law.real {ω | z * K < |X.score 0 r 0 0 ω - r * X.speed 0|} ≤ C * Real.exp (-(c*z))

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {c C T K z : ℝ}

/-- The law of the scores at one age does not depend on the time and the site. -/
lemma pair_move (a a' r : ℝ) (y y' : ℤ) (u w : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    X.law.real {ω | (X.score a r u y ω,X.score a r w y ω) ∈ B} =
      X.law.real {ω | (X.score a' r u y' ω,X.score a' r w y' ω) ∈ B} := by
  have hm : Measurable (fun F : ℝ → ℝ → ℤ → ℝ => (F r u 0,F r w 0)) :=
    measurable_id.eval.eval.eval.prodMk measurable_id.eval.eval.eval
  have h₁ := (X.score_field_law Speed.lineInput.{v} a y).comp hm
  have h₂ := (X.score_field_law Speed.lineInput.{v} a' y').comp hm
  have h := congrArg ENNReal.toReal ((h₁.trans h₂.symm).measure_mem_eq hB)
  simp only [Function.comp_def,zero_add] at h
  exact h

variable {X}

lemma calm_tail (ht : Tested X c C T K) (hK : 0 < K) (hz : 0 < z) {p : ℝ} (hp : 0 ≤ p)
    (hpT : p ≤ T) (a : ℝ) (y : ℤ) :
    X.law.real {ω | ¬ Calm X K z a p y ω} ≤ C * Real.exp (-(c*z)) := by
  have hB : MeasurableSet {q : ℝ × ℝ | ¬ max q.1 q.2 ≤ p * X.speed 0 + z*K} :=
    (measurableSet_le (measurable_fst.max measurable_snd) measurable_const).compl
  refine (le_of_eq (pair_move X a (T-p) p y 0 (1/K/2) (-(1/K/2)) hB)).trans
    (le_trans (Displace.mono_good X fun ω hn hd hω => ?_) (ht z hz).1)
  obtain ⟨x,q,hx,hq⟩ := Displace.top_path hn hd (one_div_pos.2 hK).le (T-p) p 0
  refine ⟨p,⟨hp,hpT⟩,0,⟨le_rfl,le_rfl⟩,x,q,hx,?_⟩
  have hω' : p * X.speed 0 + z*K < Displace.top X (1/K) (T-p) p 0 ω := not_le.1 hω
  rw [zero_mul,sub_zero]
  linarith only [hω',hq]

lemma score_low (ht : Tested X c C T K) (hz : 0 < z) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (y : ℤ) :
    X.law.real {ω | ¬ s * X.speed 0 - z*K ≤ X.score 0 s 0 y ω} ≤ C * Real.exp (-(c*z)) := by
  have hB : MeasurableSet {q : ℝ × ℝ | ¬ s * X.speed 0 - z*K ≤ q.1} :=
    (measurableSet_le measurable_const measurable_fst).compl
  refine (le_of_eq (pair_move X 0 0 s y 0 0 0 hB)).trans
    (le_trans (measureReal_mono fun ω hω => ?_) ((ht z hz).2 s hs hsT))
  have hω' : X.score 0 s 0 0 ω < s * X.speed 0 - z*K := not_le.1 hω
  change z*K < |X.score 0 s 0 0 ω - s * X.speed 0|
  exact lt_abs.2 (Or.inr (by linarith only [hω']))

/-- The S noise at one site. -/
lemma still_tail {a t : Time} (hat : a ≤ t) (x : ℤ) (b : ℝ) :
    X.law.real {ω | ¬ Quiet X b a t x ω} ≤ 2 * Real.exp (Real.exp 1/2 * ((t:ℝ) - a) - b) := by
  have h := still_prob (noise_law X).toStickyNoise hat x b
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1
    (le_trans (measure_mono fun ω hω => ?_) h)
  simp only [mem_ofPred_eq, Quiet, not_forall, not_le] at hω
  obtain ⟨v,hv,hw⟩ := hω
  exact ⟨v,hv,hw⟩

lemma quiet_tail {a t : Time} (hat : a ≤ t) (h1 : (t:ℝ) - a ≤ 1) (x : ℤ) (hz : 1 ≤ z) :
    X.law.real {ω | ¬ Quiet X (10*z) a t x ω} ≤ 2 * Real.exp (-1*z) := by
  refine (still_tail hat x _).trans ?_
  have he := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  gcongr
  nlinarith

variable (μ : Gaussian.Law) [IsProbabilityMeasure μ]

lemma real_second (E : Set S) : (μ.prod X.law).real {w | w.2 ∈ E} = X.law.real E := by
  have : {w : Profile ℝ × S | w.2 ∈ E} = univ ×ˢ E := by ext; simp
  rw [this, measureReal_prod_prod, probReal_univ, one_mul]

omit [IsProbabilityMeasure μ] in
lemma real_first (E : Set (Profile ℝ)) : (μ.prod X.law).real {w | w.1 ∈ E} = μ.real E := by
  have : {w : Profile ℝ × S | w.1 ∈ E} = E ×ˢ univ := by ext; simp
  rw [this, measureReal_prod_prod, probReal_univ, mul_one]

/-- The price of the event that one end is not safe. -/
theorem safe_tail {G A : ℝ} {M : ℕ} {y : ℤ} (hz : 1 ≤ z)
    (ht : Tested X c C T K)
    (hG : μ.real {P | ¬ linearProfile 2 A z y P} ≤ G * z^(-(M:ℝ))) (hK : 0 < K)
    {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    (μ.prod X.law).real {w | ¬ Safe X A K z s y w.2 w.1} ≤
      G * z^(-(M:ℝ)) + 2 * (C * Real.exp (-(c*z))) := by
  have hz0 : 0 < z := one_pos.trans_le hz
  have h : {w : Profile ℝ × S | ¬ Safe X A K z s y w.2 w.1} ⊆
      {w | w.1 ∈ {P | ¬ linearProfile 2 A z y P}} ∪
        ({w | w.2 ∈ {ω | ¬ Calm X K z 0 s y ω}} ∪
          {w | w.2 ∈ {ω | ¬ s * X.speed 0 - z*K ≤ X.score 0 s 0 y ω}}) := by
    intro w hw
    simp only [mem_union, mem_ofPred_eq]
    by_contra hh
    push Not at hh
    exact hw ⟨hh.1,hh.2.1,hh.2.2⟩
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ ((measureReal_union_le _ _).trans ?_)))
  · rw [real_first]; exact hG
  · rw [real_second, real_second]
    linarith [calm_tail ht hK hz0 hs hsT 0 y, score_low ht hz0 hs hsT y]

end TetrominoDeposition.Mix.Restrict
