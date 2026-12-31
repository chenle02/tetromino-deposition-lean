/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. The least dyadic allowance and the original
terminal scales. Book, Chapter 20. Adapted from Sh/Scales/Multiplier.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockShrink

public import TetrominoDeposition.Ages.AdmitSize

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
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap K b : ℝ}

lemma initial (I : Inputs.{u}) (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (hb : 0 < b) (hb' : tailFactor 1 1 2 * b^2 ≤ 1/64) (T : Time) :
    ∀ᶠ K : ℝ in atTop, Admissible.{u} g A cap T K := by
  let W := looseSize b cap (g 0)
  have hW : 1 ≤ W := le_max_left _ _
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (W*T)] with K hk hK
  intro r hr
  dsimp only
  intro Ω _ P _ N H
  let D := budget A T K r
  have hD : 0 < D := zero_lt_one.trans_le (budget_one E.2.1 hk hr)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr.1
  have hr₀ := zero_lt_one.trans_le hr'
  have hd : W*r ≤ D :=
    (mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ T by exact_mod_cast hr.2)
      (zero_le_one.trans hW)).trans (hK.trans
        ((le_mul_of_one_le_right (zero_le_one.trans hk) (E.2.1 r hr.1).1).trans
          (budget_lower E.2.1 (zero_le_one.trans hk) hr)))
  have he := (le_mul_of_one_le_left hr₀.le hW).trans hd
  have hg : localSlope g cap r D = cap := saturated V.lip E.1 hr₀ he
  change Within P N r (g 0) D (D / localSlope g cap r D)
  rw [hg]
  exact le_trans (loose I.1 H (zero_le_one.trans V.speed) hr.1 hb hb' E.1.1 hd
    (div_pos hD E.1.1).le le_rfl) (half_le_self hD.le)

lemma half_width (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (hr : 1 ≤ r) (hD : 0 < D) :
    0 ≤ (D/2) / localSlope g cap r (D/2) ∧
    (D/2) / localSlope g cap r (D/2) ≤ D / localSlope g cap r D := by
  have hp : (0:ℝ) < r := by exact_mod_cast zero_lt_one.trans_le hr
  have h := half_pos hD
  have hl := (lt_min E.1.1 (div_pos h hp)).trans_le (cutoff_lower V.lip E.1.1 hp h)
  have hl' := (lt_min E.1.1 (div_pos hD hp)).trans_le (cutoff_lower V.lip E.1.1 hp hD)
  have he := (cutoff_order V.convex V.lip E.1.1 hp hp h hD
    (div_le_div_of_nonneg_right (half_le_self hD.le) hp.le)).2
  rw [div_div_div_cancel_right₀ hp.ne',div_mul_eq_mul_div,div_le_iff₀ hD] at he
  exact ⟨(div_pos h hl).le,(div_le_div_iff₀ hl hl').mpr (he.trans_eq (mul_comm _ _))⟩

lemma bounded (I : Inputs.{u}) (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (H : Auxiliary.{u} g A cap) : BoundedMultiplier.{u} g A cap := by
  obtain ⟨C,c,hC,hc,aux⟩ := H
  obtain ⟨b,_,U,hb,hb',_,hU,hs⟩ := shrink.{u} hc hC (g 0) cap
  refine ⟨U,by linarith only [hU],?_⟩
  intro T hT
  obtain ⟨n,hn,hmin⟩ := least_dyadic (P := fun K => Admissible.{u} g A cap T K)
    (initial I V E hb hb' T)
  change Admissible.{u} g A cap T (2^n) at hn
  have hk : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  refine ⟨2^n,⟨hk,?_⟩,hn⟩
  by_contra! hu
  let X : Stage.{u} C c :=
    ⟨I,g,L,ν,V,A,f,cap,E,T,2^n,hk,hn,fun r hr =>
      ⟨(aux T hT _ hk hn r hr).1,(aux T hT _ hk hn r hr).2.2⟩⟩
  have hh : Admissible.{u} g A cap T (2^n/2) := by
    intro r hr
    dsimp only
    intro Ω _ P _ N h
    have he : budget A T (2^n/2) r = X.D r/2 := by
      change budget A T (2^n/2) r = budget A T (2^n) r / 2
      unfold budget
      ring
    rw [he]
    have hw := half_width V E hr.1 (Stage.pos (X := X) hr)
    exact hs X rfl rfl hu.le r hr _ hw.1 hw.2 Ω P N h
  cases n with
  | zero => norm_num at hu; linarith only [hu,hU]
  | succ n =>
    rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    exact (Nat.not_succ_le_self n) (hmin (a := n) hh)

end TetrominoDeposition.Sh.UprightScales.Mult

namespace TetrominoDeposition.Sh.UprightScales

universe u

/-- Q4d. Bound the multiplier uniformly before transferring the two
tail estimates and the connector to the original horizon. -/
theorem multiplier : Multiplier.{u} := by
  intro I g L ν V B h cap E H
  have hb := Mult.bounded I V E H
  exact ⟨hb,Mult.terminal_of_bounded V E H hb⟩

end TetrominoDeposition.Sh.UprightScales
