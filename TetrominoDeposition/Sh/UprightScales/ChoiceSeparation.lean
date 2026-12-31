/-
Le Chen. I4a, following SQ1 Q4c. Separation with positive probability, Chapter 20.
Adapted for the anchor field from this project's Ages modules, WinnerTail, WinnerTailGap,
PairProbability. Adapted from Sh/Scales/ChoiceSeparation.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

def AtEnd (X : Diagram Ω) (c C u r l D ξ : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t →
    (∀ y : ℤ, X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 r u x y ω q ∧
      t*D < q - r*X.speed u + l/2*|(x:ℝ)-y-ξ*r|} ≤ C*Real.exp (-c*t)) ∧
    X.law.real {ω | t*D < r*X.speed u - X.score 0 r u 0 ω} ≤ C*Real.exp (-c*t)

lemma end_of_tails {g : ℝ → ℝ} {B : Time → ℝ} {ν : Measure (Profile ℝ)} {r : Time}
    {l D C c : ℝ} (X : Diagram Ω) (hm : Model.{v} g B ν) (hl : 0 < l) (hD : 0 < D)
    (ht : UprightScales.Tails.{v} (g 0) r D l C c) : X.AtEnd c C 0 r l D 0 := by
  intro t ht'
  obtain ⟨ha,hb⟩ := ht Ω X.law X.N X.clocks t ht'
  rw [neg_mul,X.speed_eq hm,X.score_zero,physical,Real.toNNReal_coe]
  refine ⟨?_,hb r le_rfl⟩
  intro y
  refine (measureReal_mono ?_).trans (ha {y} ?_)
  · rintro ω ⟨x,q,⟨k,hk,rfl⟩,hq⟩
    refine ⟨r,le_rfl,y,rfl,x,k,?_,?_⟩
    · rw [tsub_self]
      simpa only [slabWeight,X.slab_zero,physical,Real.toNNReal_coe,initialWindow] using hk
    · simpa only [zero_mul,add_zero,sub_zero] using hq
  · rintro i rfl j rfl
    rw [sub_self,abs_zero]
    exact (div_pos hD hl).le

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ t : ℝ}

lemma winner_shortfall (h : LineInput.{v}) (ht : X.AtEnd c C u r l D ξ)
    (_hr : 0 ≤ r) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | t*D < r*X.speed u - X.score 0 r u y ω} ≤ C*Real.exp (-c*t) := by
  have hm : MeasurableSet {s : ℝ | t*D < r*X.speed u - s} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  have he : X.law.real {ω | t*D < r*X.speed u - X.score 0 r u y ω} =
      X.law.real {ω | t*D < r*X.speed u - X.score 0 r u 0 ω} :=
    congrArg ENNReal.toReal ((X.score_law h 0 r u y).measure_mem_eq hm)
  rw [he]
  exact (ht t ht').2

/-- Uniform over ties at a prescribed terminal site. -/
lemma winner_tail (h : LineInput.{v}) (ht : X.AtEnd c C u r l D ξ)
    (hl : 0 < l) (hr : 0 ≤ r) (_hD : 0 < D) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | ∃ z : ℤ, X.HasScore 0 r u z y ω (X.score 0 r u y ω) ∧
      (4*t)*(D/l) < |(z:ℝ)-y-ξ*r|} ≤ 2*C*Real.exp (-c*t) := by
  have hs := winner_shortfall h ht hr ht' y
  have hp := (ht t ht').1 y
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  rintro ω ⟨z,hz,hz'⟩
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hn' : r*X.speed u - X.score 0 r u y ω ≤ t*D := not_lt.mp hn
  refine ⟨z,X.score 0 r u y ω,hz,?_⟩
  rw [← mul_div_assoc] at hz'
  linarith only [hn',(div_lt_iff₀ hl).mp hz']

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ t m w a : ℝ} {j z p q : ℤ}

/-- Only displacement bounds are used, so the comparison holds for
any three maximizing starts within these windows. -/
lemma winner_gap (hm : 1 ≤ m) (hw : 1 ≤ w) (hj : j = ⌈(4*m+2)*w⌉)
    (hz : |(z:ℝ)-a| ≤ m*w) (hp : |(p:ℝ)-j-a| ≤ m*w)
    (hq : |(q:ℝ)-(-j:ℤ)-a| ≤ m*w) :
    (p:ℝ)-z ∈ Icc w ((6*m+3)*w) ∧ (z:ℝ)-q ∈ Icc w ((6*m+3)*w) := by
  have hlo : (4*m+2)*w ≤ (j:ℝ) := by rw [hj]; exact Int.le_ceil _
  have hhi : (j:ℝ) < (4*m+2)*w + 1 := by rw [hj]; exact Int.ceil_lt_add_one _
  have hm' := mul_le_mul_of_nonneg_right hm (zero_le_one.trans hw)
  rw [Int.cast_neg] at hq
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  constructor <;> constructor <;>
    linarith only [hlo,hhi,hw,hm',hz₁,hz₂,hp₁,hp₂,hq₁,hq₂]

/-- The three winners exist together and are ordered with a quantitative
gap, except on a single event bounded by the sum of the three tails. -/
lemma winner_gap_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.AtEnd c C u r l D ξ) (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D)
    (ht' : 1 ≤ t) (hw : 1 ≤ D/l) (hj : j = ⌈(4*(4*t)+2)*(D/l)⌉) :
    X.law.real {ω | ¬ ∃ z p q : ℤ,
      X.HasScore 0 r u z 0 ω (X.score 0 r u 0 ω) ∧
      X.HasScore 0 r u p j ω (X.score 0 r u j ω) ∧
      X.HasScore 0 r u q (-j) ω (X.score 0 r u (-j) ω) ∧
      (p:ℝ)-z ∈ Icc (D/l) ((6*(4*t)+3)*(D/l)) ∧
      (z:ℝ)-q ∈ Icc (D/l) ((6*(4*t)+3)*(D/l))} ≤ 6*C*Real.exp (-c*t) := by
  let E (y : ℤ) := {ω | ∃ x : ℤ, X.HasScore 0 r u x y ω (X.score 0 r u y ω) ∧
    (4*t)*(D/l) < |(x:ℝ)-y-ξ*r|}
  have he (y : ℤ) : X.law.real (E y) ≤ 2*C*Real.exp (-c*t) :=
    winner_tail h ht hl hr hD ht' y
  have hu : X.law.real (E 0 ∪ E j ∪ E (-j)) ≤ 6*C*Real.exp (-c*t) :=
    (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (he 0) (he j))) (he (-j))).trans_eq (by ring))
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hn
  by_contra bad
  obtain ⟨z,hz⟩ := score_winner hω.1 hω.2 0 r u 0
  obtain ⟨p,hp⟩ := score_winner hω.1 hω.2 0 r u j
  obtain ⟨q,hq⟩ := score_winner hω.1 hω.2 0 r u (-j)
  have hz' : |(z:ℝ)-(0:ℤ)-ξ*r| ≤ (4*t)*(D/l) :=
    le_of_not_gt fun ht => bad (Or.inl (Or.inl ⟨z,hz,ht⟩))
  rw [Int.cast_zero,sub_zero] at hz'
  refine hn ⟨z,p,q,hz,hp,hq,winner_gap (by linarith only [ht'] : 1 ≤ 4*t) hw hj hz' ?_ ?_⟩
  · exact le_of_not_gt fun ht => bad (Or.inl (Or.inr ⟨p,hp,ht⟩))
  · exact le_of_not_gt fun ht => bad (Or.inr ⟨q,hq,ht⟩)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r D l ξ c C t L η M J : ℝ}

lemma pair_probability (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.AtEnd c C u r l D ξ) (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D)
    (hw : 1 ≤ D/l) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (ht' : 1 ≤ t) (htail : 6*C*Real.exp (-c*t) ≤ η/16)
    (hR : L*(6*(4*t)+3) ≤ M) (hc : L*(6*(4*t)+3) ≤ M*(η/16))
    (hg : η/2 < X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω}) :
    η/4 ≤ X.law.real (X.pairEvent (1/(4*L)) M u r D (D/l)) := by
  let j : ℤ := ⌈(4*(4*t)+2)*(D/l)⌉
  have h₁ : 1 ≤ 6*(4*t)+3 := by linarith only [ht']
  have hM := (mul_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le h₁)).trans_le hR
  obtain ⟨hj,hp,hm⟩ := price_pair (j := j) h hk r hl hD hL ht' hM hc hw rfl u
  have hf := (winner_gap_tail (j := j) h hk ht hl hr hD ht' hw rfl).trans htail
  have hbad := (measureReal_union_le _ _).trans (add_le_add hp hm)
  have hall := (measureReal_union_le _ _).trans (add_le_add hf hbad)
  let E := X.pairEvent (1/(4*L)) M u r D (D/l)
  have h' := (measureReal_union_le E _).trans (add_le_add le_rfl hall)
  have hle : X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω} ≤
      X.law.real E + (η/16 + (η/16 + η/16)) := by
    refine le_trans ?_ h'
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hk.1] with ω hω hgain
    refine or_iff_not_imp_right.mpr fun hbad' => ?_
    simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_lt] at hbad'
    obtain ⟨⟨z,p,q,hz,hp',hq,hzp,hzq⟩,hp'',hm''⟩ := hbad'
    refine record_exchange h hω.1 hω.2 hl hL hD h₁ hR hj hz hp' hq hzp hzq ?_ hp'' hm''
    change J*D/2 < X.tiltGain u r (L*l) ω at hgain
    exact lt_of_le_of_lt (by linarith only [le_mul_of_one_le_left hD.le hJ]) hgain
  change η/4 ≤ X.law.real E
  linarith only [hg,hle,show 0 ≤ X.law.real E from measureReal_nonneg]

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
