/- Le Chen. V.2. Compare a long piece with the fixed-endpoint path from III.3. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Motion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open Shells.Diameter

variable {S : Scales} {g : ℝ → ℝ} {F : Shells.Variables.Shape}
  {α D β ε C p L K B₀ : ℝ} {k : ℕ} {T : Time} {n : Counts} {A : Sources}
  {q : History} {a b : Layer}

lemma piece (hs : S.Physical g) (hf : F.Valid S g B₀) (hK : 0 < K)
    (hr : Ready S F α D β ε C p L K k T)
    (hn : good n) (hm : Motion S T n ((T:ℝ)^(D+1)) ((T:ℝ)^β) C (ell α D β T) p)
    (hc : SlabCost.Comparison S (g 0) F (1/8) K k (-(T:ℝ)) T 0 (α*Real.log T) (axis n))
    (hA : ∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) (hq : Near T A (S.B ((T:ℝ)^β)) n q)
    (ha : q.On none a) (hb : q.On none b) (hh : (T:ℝ)^β ≤ time b - time a) :
    cost (g 0) (q.restrict a b) ≤ (T:ℝ)^ε * S.B (time b-time a) := by
  let h := time b-time a
  let z := (q.site b:ℝ)-q.site a
  let l := ell α D β T
  let e := Interior.allowance S T 0 (α*Real.log T) h (q.site a) (q.site b)
  have hs₀ := zero_lt_one.trans_le (hs.t₀_ge.trans hr.scale)
  have hh' : 0 < h := hs₀.trans_le hh
  have hab : time a < time b := sub_pos.mp hh'
  have h₁ : -(T:ℝ) ≤ time a := Prod.Lex.monotone_fst _ _ (hq.1.2.1.symm.trans_le ha.2.1)
  have h₂ : time b ≤ -(T:ℝ)+T := by
    rw [neg_add_cancel]
    have h' : time b ≤ time (post 0) := Prod.Lex.monotone_fst _ _ (hb.2.2.trans_eq hq.1.2.2)
    change time b ≤ -(↑(0:Time):ℝ) at h'
    simpa using h'
  obtain ⟨hi,hz⟩ := displacement hs hr hn hm hA hq ha hb hh
  have hcone := hz.trans (hr.cone _ hh)
  have he : e ∈ Icc 0 l := allowance hs hr hh _ _ hi
  have he' := pow_le_pow_left₀ he.1 he.2 k
  have hfit := (mul_le_mul_of_nonneg_left he' hK.le).trans (hr.error.trans hh)
  obtain ⟨w,hw,hcost⟩ :=
    (hc a b ha.1 hb.1 h₁ h₂ hab (q.site a) (q.site b)).2 hcone hfit
  have hmiddle := middle hn hq ha hb (Prod.Lex.le_iff.mpr (.inl hab)) (g 0) hw
  change cost (g 0) w ≤ (1+1/8)*F.Φ h z + K*S.errB h*e^k at hcost
  rw [Scales.errB,max_eq_right (hr.scale.trans hh)] at hcost
  have hW := power_width_pos hs hh'
  have hz' : |z| / S.W h ≤ C*l^p :=
    (div_le_iff₀ hW).mpr (hz.trans_eq (mul_right_comm _ _ _))
  have hB := hs.pos h hh'
  have hp := (hr.shape h hh z hcone).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le))
      (add_le_add_right hz' 1) F.m) (mul_nonneg (zero_le_one.trans hf.C_ge) hB.le))
  have hslack : S.B ((T:ℝ)^β) ≤ S.B h := hs.mono hs₀ hh' hh
  have herror := mul_le_mul_of_nonneg_left he' (mul_nonneg hK.le hB.le)
  have htot := mul_le_mul_of_nonneg_right hr.budget hB.le
  change ((1+1/8)*F.C*(1+C*l^p)^F.m + K*l^k + 1)*S.B h ≤ (T:ℝ)^ε * S.B h at htot
  change cost (g 0) (q.restrict a b) ≤ (T:ℝ)^ε * S.B h
  linarith only [hmiddle,hcost,hp,hslack,herror,htot]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
