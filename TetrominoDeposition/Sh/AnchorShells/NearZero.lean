/-
Le Chen. Square IV.2. Put the cut at zero and compare observations of a controlled path to
either face at zero. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Ordinary

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (nearTime nearSite time_mono earlier before_after before_layer after_layer)
open Cell (AxisZ)

variable {d : Data} {z : Cut} {X : AxisZ} {n : Counts} {a b c : Layer}
  {p q u : History} {v r K Z δ η B W H R L : ℝ} {o : ZeroOption}

lemma rest_time (h : z.1 ∈ Icc (0:ℝ) d.T) :
    -((d.T - z.1.toNNReal : Time):ℝ) = origin d z := by
  rw [origin,NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr h.2),Real.coe_toNNReal _ h.1]
  ring

lemma face_time (h : z.1 ∈ Icc (0:ℝ) d.T) (hz : 0 < z.1) :
    Vacancy.face d.T z.1.toNNReal = after (origin d z) := by
  rw [Vacancy.face,ite_eq_right (Real.toNNReal_pos.mpr hz).ne',post]
  exact congrArg after (rest_time h)

lemma site_place (h : z.1 ∈ Icc (0:ℝ) d.T) (p : History) (c : Layer) :
    (carry (-origin d z) (-z.2) p).site c = p.site ((trial d n z).place c) - z.2 := by
  have e : (trial d n z).place c = moveLayer (origin d z) c := by
    change toLex (time c - ((d.T - z.1.toNNReal : Time):ℝ), (ofLex c).2) = _
    rw [sub_eq_add_neg,rest_time h]
    rfl
  rw [e,sub_eq_add_neg,← carry_site (s := -origin d z) (y := -z.2),moveLayer_neg]

lemma on_across (hu : u.Across X o a b) (hc : IsLayer o c) (hl : a ≤ c) (hr : c ≤ b) :
    u.On o c := ⟨hc,hu.2.1.trans_le hl,hr.trans_eq hu.2.2.symm⟩

lemma to_zero (ctl : Variables.Square.Controlled u o v (56*r) (L*W) (L*B) (δ*r) (η*W))
    (hc : u.On o c) (ht : |time c| ≤ 8*r)
    (ha : u.On o a) (ht' : time a = 0) (hx : |(u.site a:ℝ)| ≤ W) :
    |(u.site c:ℝ)-u.site a| ≤ (L+1)*W ∧
      (|time c| ≤ δ*r → |(u.site c:ℝ)-u.site a| ≤ η*W) := by
  have hr := abs_nonneg (time c)
  have nc : nearTime (56*r) c := by unfold nearTime; linarith only [ht,hr]
  have na : nearTime (56*r) a := by
    rw [nearTime,ht',abs_zero]; linarith only [ht,hr]
  constructor
  · have h1 : |(u.site c:ℝ)| ≤ L*W := ctl.1 c hc nc
    exact (abs_sub _ _).trans ((add_le_add h1 hx).trans_eq (by ring))
  · intro h
    rcases le_total a c with ha'|ha'
    · apply (ctl.2 _ _ ha hc ha' na nc).2
      rw [ht',sub_zero]
      exact (le_abs_self _).trans h
    · rw [abs_sub_comm]
      apply (ctl.2 _ _ hc ha ha' nc na).2
      rw [ht',zero_sub]
      exact (neg_le_abs _).trans h

lemma in_center (hr : 0 < r) (hl : 58*r ≤ z.1) (hu : z.1+58*r ≤ d.T)
    (ht : |time c| ≤ 8*r) :
    moveLayer (-origin d z) (pre d.T) ≤ c ∧ c ≤ moveLayer (-origin d z) (post 0) := by
  rw [abs_le] at ht
  constructor
  · apply le_of_lt; apply earlier; rw [move_time,pre_time,origin]; linarith only [ht.1,hl,hr]
  · apply le_of_lt; apply earlier; rw [move_time,last_time,origin]; linarith only [ht.2,hu,hr]

end TetrominoDeposition.Sh.AnchorShell
