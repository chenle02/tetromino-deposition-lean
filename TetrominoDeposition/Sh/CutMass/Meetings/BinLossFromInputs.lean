/- Le Chen. V.1. Narrow-bin loss for the square panel. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Mean
public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Radius
public import TetrominoDeposition.Shells.Selected.DeficitStrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

open Graphical Shells Anchor
open Shells.Variables (Scales)
open ProbabilityTheory
open scoped NNReal
open Sh.SlabCost (cost)

universe u

open Loss

/-- First work at age t with origin zero. All constants are uniform in
the centre and the realization of the square clocks. -/
lemma Loss.initial (q9 : AnchorSpatialMoments.{u}) (q10 : AnchorInverseScale.{u})
    (q11 : AnchorDurations.{u}) {g : ℝ → ℝ} {S : Scales} (hg : Speed.{u} g)
    (hs : S.Physical g) :
    ∃ k d rate T : ℝ, 0 < k ∧ 0 < d ∧ 0 < rate ∧ 1 ≤ T ∧
      ∀ (t : Time), T ≤ (t:ℝ) → ∀ i : ℤ,
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          let X := Loss.height N t i ⌊d*S.W t⌋₊
          let f := fun ω => Real.exp (-rate * (g 0*t - X ω) / S.B t)
          Integrable f P ∧ (∫ ω, f ω ∂P) ≤ Real.exp (-k) := by
  obtain ⟨C,c,l,D,T,hc,hl,hT,hH,htail⟩ := common_data hg hs q10 q11
  obtain ⟨e,he,hgap⟩ := site_gap (C := C) hs hc hl hT hH
  obtain ⟨d,hd,hd₁,hbin⟩ := narrow q9 he
  obtain ⟨k,rate,hk,hr,hstrict⟩ := Selected.deficit_strict.{u}
    (half_pos hc) (half_pos he) (bound_pos C hc)
  refine ⟨k,d,rate,T,hk,hd,hr,hs.t₀_ge.trans hT,?_⟩
  intro t ht i Ω _ P _ N hn X f
  have hp := zero_lt_one.trans_le (hs.t₀_ge.trans (hT.trans ht))
  have hB := hs.pos _ hp
  have htail' := htail Ω P N hn
  have hid := Duration.flat_identDistrib hn t i 0
  rw [zero_add] at hid
  have hi := hid.symm.integrable_snd ((hH Ω P N hn t ht).1.integrable (by norm_num))
  obtain ⟨hX,hpeak⟩ := hbin Ω P N hn t hp i _ hB hi
  change Integrable X P at hX
  rw [hid.integral_eq] at hpeak
  let Y := fun ω => (g 0*t - X ω) / S.B t
  have hY : Integrable Y P := ((integrable_const _).sub hX).div_const _
  have hmean : e/2 ≤ ∫ ω, Y ω ∂P := by
    unfold Y
    rw [integral_div,integral_sub (integrable_const _) hX,integral_const,probReal_univ,
      one_smul,le_div_iff₀ hB]
    change (∫ ω, X ω ∂P) ≤ _ at hpeak
    linarith only [hpeak,hgap Ω P N hn htail' t ht]
  have hR : 0 ≤ d*S.B t^2 := by positivity
  have hupper := mul_le_of_le_one_left (sq_nonneg (S.B t)) hd₁
  have hexp : Integrable (fun ω => Real.exp (c/2 * |Y ω|)) P ∧
      (∫ ω, Real.exp (c/2 * |Y ω|) ∂P) ≤ bound C c := by
    simp only [Y,abs_div,abs_of_pos hB,abs_sub_comm (g 0*t),← mul_div_assoc]
    exact peak_exp hn htail' hc t ht hB i hR hupper
  have h := hstrict hY hmean hexp.1 hexp.2
  simpa only [Y,← mul_div_assoc,f] using h

/-- V.1. The initial-bin estimate transfers to the exact minimum on
each signed panel by the law of its local count record. -/
theorem binLossFromInputs : BinLossFromInputs.{u} := by
  intro q9 q10 q11 g S hg hs
  obtain ⟨k,d,rate,T,hk,hd,hr,hT,hi⟩ := Loss.initial q9 q10 q11 hg hs
  refine ⟨k,d,rate,T,hk,hd,hr,hT,?_⟩
  intro r ht a ha i Ω _ P _ N hn
  have hp := (zero_lt_one.trans_le (hT.trans ht)).le
  have hR : 0 ≤ d*S.W r := mul_nonneg hd.le (sq_nonneg _)
  obtain ⟨L,hL,hmin,hlaw⟩ := local_law hn ha hp i (g 0) hR
  refine ⟨L,hL,hmin,?_⟩
  have h := hi r.toNNReal (by rwa [Real.coe_toNNReal _ hp]) i Ω P N hn
  dsimp only at h
  rw [Real.coe_toNNReal _ hp] at h
  have hm : Measurable (fun x : ℝ => Real.exp (-rate * x / S.B r)) := by fun_prop
  have hid := hlaw.comp hm
  exact ⟨hid.symm.integrable_snd h.1,hid.integral_eq.trans_le h.2⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
