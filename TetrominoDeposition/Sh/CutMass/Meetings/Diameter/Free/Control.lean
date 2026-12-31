/- Le Chen. IV.3. Lower cost and within-interval motion, using Costs.Path. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Path
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FreeTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

open Costs

variable {S : Scales} {g : ℝ → ℝ} {F : Shells.Variables.Shape}
  {α D β ε C p L K B₀ : ℝ} {k : ℕ} {T : Time} {n : Counts} {A : Sources}
  {q : History}

/-- The original path has the lower slab bound. Upper cost uses the
replacement on that very piece. Both intermediate sites are tested
against the same suffix with the same time budget. -/
lemma control (hs : S.Physical g) (hf : F.Valid S g B₀) (hK : 0 < K)
    (hr : Ready S F α D β ε C p L K k T)
    (hcost : K * ell α D β T ^ k ≤ (T:ℝ)^ε)
    (hmove : 2*C * ell α D β T ^ p ≤ (T:ℝ)^ε)
    (hn : good n) (hm : Motion S T n ((T:ℝ)^(D+1)) ((T:ℝ)^β) C (ell α D β T) p)
    (hc : SlabCost.Comparison S (g 0) F (1/8) K k (-(T:ℝ)) T 0 (α*Real.log T) (axis n))
    (hA : ∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) (hq : Near T A (S.B ((T:ℝ)^β)) n q) :
    Ramp.RangeCost S (g 0) ((T:ℝ)^β) ((T:ℝ)^ε) q := by
  intro a b ha hb hab h hh
  have hs₀ := zero_lt_one.trans_le (hs.t₀_ge.trans hr.scale)
  have hh' : 0 < h := hs₀.trans_le hh
  have hi := (displacement hs hr hn hm hA hq ha hb hh).1
  have ia : a ∈ Icc (pre T) (post 0) := by rw [← hq.1.2.1,← hq.1.2.2]; exact ha.2
  have ib : b ∈ Icc (pre T) (post 0) := by rw [← hq.1.2.1,← hq.1.2.2]; exact hb.2
  refine ⟨abs_le.mpr ⟨?_,Costs.piece hs hf hK hr hn hm hc hA hq ha hb hh⟩,?_⟩
  · have h₁ : -(T:ℝ) ≤ time a := Prod.Lex.monotone_fst _ _ ia.1
    have h₂ : time b ≤ -(T:ℝ)+T := by
      have h' : time b ≤ -(↑(0:Time):ℝ) := Prod.Lex.monotone_fst _ _ ib.2
      simpa using h'
    have hep : Endpoints (axis n) none a b (q.site a) (q.site b) (q.restrict a b) :=
      ⟨CuttingPlanarity.restrict_across hq.1.1 ha.1 hb.1 ⟨ha.2.1,hab,hb.2.2⟩,rfl,
        CuttingPlanarity.site_piece hq.1.1.2.2.2.1 (show b ∈ Icc a b from ⟨hab,le_rfl⟩)⟩
    let e := Interior.allowance S T 0 (α*Real.log T) h (q.site a) (q.site b)
    have he : e ∈ Icc 0 (ell α D β T) := Costs.allowance hs hr hh _ _ hi
    have hu : K*e^k ≤ (T:ℝ)^ε :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1 he.2 k) hK.le).trans hcost
    have hx := (hc a b ha.1 hb.1 h₁ h₂ (sub_pos.mp hh') (q.site a) (q.site b)).1 _ hep
    rw [Scales.errB,max_eq_right (hr.scale.trans hh)] at hx
    let z := (q.site b:ℝ) - q.site a
    change (1-1/8)*F.Φ h z - K*S.B h*e^k ≤ Refill.cost (g 0) (q.restrict a b) at hx
    linarith only [hx,hf.nonneg h z hh'.le,mul_le_mul_of_nonneg_right hu (hs.pos h hh').le]
  · intro c d hc' hd ic id
    have move (u : Layer) (hu : q.On none u) (iu : u ∈ Icc a b) :
        |(q.site u:ℝ)-q.site a| ≤ C * S.W h * ell α D β T ^ p := by
      have hj := iu.2.trans ib.2
      have hx := hm a ⟨(span_instant T).1,ha.1,ia⟩ ⟨ha.1,(span_instant 0).2.1,ia.2,le_rfl⟩
        h ⟨hh,sub_le_sub (Prod.Lex.monotone_fst _ _ ib.2) le_rfl⟩ _
        (cut_path hq.1 ha.1 ia).2.1 hi (fun _ => Costs.suffix hn hq ha)
        u ⟨ha.1,hu.1,iu.1,hj⟩ ⟨hu.1,(span_instant 0).2.1,hj,le_rfl⟩
        (sub_le_sub (Prod.Lex.monotone_fst _ _ iu.2) le_rfl)
      rw [CuttingPlanarity.site_piece hq.1.1.2.2.2.1
        (show u ∈ Icc a (post 0) from ⟨iu.1,hj⟩)] at hx
      exact hx
    have hx := abs_sub_le (q.site c:ℝ) (q.site a:ℝ) (q.site d:ℝ)
    rw [abs_sub_comm (q.site a:ℝ)] at hx
    linarith only [hx,move c hc' ic,move d hd id,
      mul_le_mul_of_nonneg_right hmove (power_width_pos hs hh').le]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
