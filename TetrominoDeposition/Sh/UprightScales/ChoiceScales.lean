/-
Le Chen. I4a, following SQ1 Q4c. Uniform choices and two tails at each admissible age.
Adapted from Sh/Scales/ChoiceScales.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoicePair
public import TetrominoDeposition.Sh.UprightScales.Budget
public import TetrominoDeposition.Ages.ChoiceScales
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open TetrominoDeposition.Sh.UprightScales.Path (Diagram)

def HasChoices (g : ℝ → ℝ) (B : Time → ℝ) (cap K k : ℝ) : Prop :=
  ∀ T : Time, 1 ≤ T → ∀ A : ℝ, 1 ≤ A → Admissible.{u} g B cap T A →
    ∀ r ∈ Icc 1 T,
      let D := budget B T A r
      let l := localSlope g cap r D
      let w := D/l
      Tails.{u} (g 0) r D l K k ∧
        (l < cap → Choice.{u} (g 0) r D w K k 1 ∧ Choice.{u} (g 0) r D w K k (-1))

lemma tails_weaken {v D l C c K k : ℝ} {r : Time} (ht : Tails.{u} v r D l C c)
    (hC : 0 < C) (hc : k ≤ c) (hK : C ≤ K) : Tails.{u} v r D l K k := by
  intro S ms Q hq N hn z hz
  obtain ⟨ha,hb⟩ := ht S Q N hn z hz
  have he := mul_le_mul hK
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hz))))
    (Real.exp_pos _).le (hC.le.trans hK)
  exact ⟨fun J h => (ha J h).trans he,fun p h => (hb p h).trans he⟩

variable {g : ℝ → ℝ} {B h L : Time → ℝ} {ν : Measure (Profile ℝ)}
  {cap D : ℝ} {r : Time}

lemma local_pos (hm : Model.{u} g L ν) (hc : 0 < cap) (hr : 1 ≤ r) (hd : 0 < D) :
    0 < localSlope g cap r D :=
  let hp : 0 < (r:ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr)
  (lt_min hc (div_pos hd hp)).trans_le (cutoff_lower hm.lip hc hp hd)

lemma all_choices (hi : Inputs.{u}) (hp : FlatPathTest.{u}) (hm : Model.{u} g L ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ cap ∈ Ioc 0 δ, ∀ B h, Regular g L B h cap →
      ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ HasChoices.{u} g B cap K k := by
  obtain ⟨η,A,C,c,hη,hA,hC,hc,hrule⟩ := hp hi g L ν hm
  obtain ⟨n,W,δ,hn,hv,he₀,he',hW,hj,ha,hδ,hb⟩ :=
    Ages.Diagram.choice_scales (a := 1/4) (M := 2*g 0) (by norm_num)
      (by linarith only [hm.speed]) hη.1 hA
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hC₀ := add_pos hC (Real.exp_pos c)
  obtain ⟨k,K,hk,hK,hkc,hCK,hpair⟩ := choice_constants.{u} hη.1
    (show 1 ≤ W from hn₁.trans hj) (div_pos hc hn₀) hC₀
  refine ⟨δ,hδ.1,hδ.2.le,?_⟩
  intro cap hcap B h he
  refine ⟨K,k,hK,hk,?_⟩
  intro T _ H hH had r hr D l w
  have hr' : 0 < (r:ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr.1)
  have hd : 1 ≤ D := budget_one he.2.1 hH hr
  have hd₀ := zero_lt_one.trans_le hd
  have hl : 0 < l := local_pos hm hcap.1 hr.1 hd₀
  have hmax := (greatest hm.lip hcap.1 r hd₀).1
  have hl' : l ≤ 1 := hmax.1.2.trans he.1.2
  have hloc : Local.{u} (g 0) r D l := fun X => X.admissible_moments hi hm he hH had hr
  have ht := local_tails hi hm hrule hr.1 hd ⟨hl,hl'⟩ hmax.2 hloc hn hv
    he₀ hc hC
  refine ⟨tails_weaken ht hC₀ hkc hCK,fun hlt => ?_⟩
  have hs : W*l ≤ 1 := (mul_le_mul_of_nonneg_left (hlt.le.trans hcap.2)
    (hn₀.le.trans hj)).trans hb
  exact hpair hi hm ht hl hd₀ ((one_le_div hl).mpr (hl'.trans hd)) hn₁
    (forced_gain hi hm hrule hr.1 hd hl (cutoff_tight hm.lip hcap.1 hr' hd₀ hlt)
      hloc hn₁ hv he' hW hj ha hs)

end TetrominoDeposition.Sh.UprightScales.Control
