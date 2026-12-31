/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Uniform choice scales up to the fourth root
of the horizon. Book, Chapter 20. Adapted from Sh/Scales/PairScales.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TerminalScale
public import TetrominoDeposition.Sh.UprightScales.PathField

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {M K R : ℝ} {j : ℕ}

def order (T : Time) := (T:ℝ)^(1/4:ℝ)

lemma slope_floor (V : Model.{u} g L ν) (E : Regular g L A f cap) (hT : 1 ≤ T) :
    cap ≤ f T * T := by
  have hp : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht := zero_lt_one.trans_le hp
  have hb := (E.2.1 T hT).1
  have he := (greatest V.lip E.1.1 T (zero_lt_one.trans_le hb)).unique (E.2.1 T hT).2.2.2
  have hh := cutoff_lower V.lip E.1.1 ht (zero_lt_one.trans_le hb)
  rw [he] at hh
  exact (div_le_iff₀ ht).mp ((le_min (div_le_self E.1.1.le hp)
    (div_le_div_of_nonneg_right (E.1.2.trans hb) ht.le)).trans hh)

/-- Size comparison of Ages.CommonScalePiece, with the given root envelope. -/
lemma root_piece (hM : 1 ≤ M) (hR : 0 < R) (hb : 0 < b) (hT : 1 ≤ T)
    (hq : M*R/b < order T) (hj : 1 ≤ j) (hjq : (j:ℝ) ≤ order T) :
    M*(R*Real.sqrt T) < (T:ℝ)/j*b := by
  have ht : (0:ℝ) < T := by exact_mod_cast zero_lt_one.trans_le hT
  have hp : 0 < order T := Real.rpow_pos_of_pos ht _
  have hqq : order T*order T = Real.sqrt T := by
    unfold order
    rw [← Real.rpow_add ht,show (1:ℝ)/4+1/4 = 1/2 by ring,Real.sqrt_eq_rpow]
  have hh := (div_lt_iff₀ hb).mp hq
  have hm := zero_lt_one.trans_le hM
  rw [div_mul_eq_mul_div,lt_div_iff₀ (Nat.cast_pos.mpr hj)]
  calc
    _ ≤ M*(R*Real.sqrt T)*order T := mul_le_mul_of_nonneg_left hjq (by positivity)
    _ = (M*R)*(Real.sqrt T*order T) := by ring
    _ < order T*b*(Real.sqrt T*order T) := mul_lt_mul_of_pos_right hh (by positivity)
    _ = b*(Real.sqrt T*(order T*order T)) := by ring
    _ = T*b := by rw [hqq,← sq,Real.sq_sqrt ht.le,mul_comm]

def Pieces (v c C M B w : ℝ) (T : Time) : Prop :=
  ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ order T →
    ∃ (r : Time) (D W : ℝ), j*r = T ∧ 0 < D ∧ 0 < W ∧ D ≤ M*B ∧ w ≤ j*W ∧
      Choice.{u} v r D W C c 1 ∧ Choice.{u} v r D W C c (-1)

lemma pieces (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (ha : Auxiliary.{u} g A cap) (hb : BoundedMultiplier.{u} g A cap) :
    ∃ C c M U : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M ∧ 0 < U ∧
      ∀ T : Time, 1 ≤ T → U < order T →
      Pieces.{u} (g 0) c C M (A T) (Upright.Scale.reach A f T) T := by
  obtain ⟨C,c,hC,hc,hh⟩ := ha
  obtain ⟨M,hM,hm⟩ := hb
  obtain ⟨R,hR,hroot⟩ := E.2.2
  have hg := V.positive cap E.1.1
  have hm' := zero_lt_one.trans_le hM
  refine ⟨C,c,M,M*R/(g cap-g 0),hC,hc,hM,by positivity,?_⟩
  intro T hT hq j hj hjq
  obtain ⟨K,⟨hk,hk'⟩,had⟩ := hm T hT
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hjT : (j:ℝ) ≤ T := hjq.trans ((Real.rpow_le_rpow_of_exponent_le hT'
    (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _))
  let r := T/(j:Time)
  have hj' : (1:Time) ≤ j := by exact_mod_cast hj
  have hr : r ∈ Icc 1 T := ⟨(one_le_div (zero_lt_one.trans_le hj')).mpr
    (by exact_mod_cast hjT),div_le_self bot_le hj'⟩
  let D := budget A T K r
  have hd := zero_lt_one.trans_le (budget_one E.2.1 hk hr)
  have hr' : (0:ℝ) < r := by exact_mod_cast zero_lt_one.trans_le hr.1
  have hl := (lt_min E.1.1 (div_pos hd hr')).trans_le (cutoff_lower V.lip E.1.1 hr' hd)
  have hw := div_pos hd hl
  have he : (T:ℝ)/r = j := by
    simp only [r,NNReal.coe_div,NNReal.coe_natCast,div_div_cancel₀ (zero_lt_one.trans_le hT').ne']
  have hD : D ≤ M*A T := by
    have hd' := budget_ratio E.2.1 hk hr.1 hr.2 le_rfl
    rw [he,budget_end A K hT] at hd'
    have h₁ := Real.one_le_rpow (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : (0:ℝ) ≤ 1/8)
    exact ((one_le_div hd).mp (hd'.symm ▸ h₁ : 1 ≤ K*A T / budget A T K r)).trans
      (mul_le_mul_of_nonneg_right hk' (zero_le_one.trans (E.2.1 T hT).1))
  have hh' : localSlope g cap r D < cap := by
    have hx : D < (r:ℝ)*(g cap-g 0) := by
      simp only [r,NNReal.coe_div,NNReal.coe_natCast]
      exact hD.trans_lt ((mul_le_mul_of_nonneg_left (hroot T hT) hm'.le).trans_lt
        (root_piece hM hR hg hT hq hj hjq))
    have ht := (greatest V.lip E.1.1 (r:ℝ) hd).1
    exact lt_of_le_of_ne ht.1.2 fun e => hx.not_ge (by rw [← e]; exact ht.2)
  refine ⟨r,D,_,mul_div_cancel₀ _ (zero_lt_one.trans_le hj').ne',hd,hw,hD,?_,
    (hh T hT K hk had r hr).2.1 hh'⟩
  have hu := (local_width_ratio V.convex V.lip E.1.1 E.2.1 hk hr.1 hr.2 le_rfl).2
  rw [he] at hu
  exact (terminal_scale V.convex V.lip E.1.1 E.2.1 hk hT).2.2.1.trans
    ((div_le_iff₀ hw).mp hu)

end TetrominoDeposition.Sh.UprightScales.Compare
