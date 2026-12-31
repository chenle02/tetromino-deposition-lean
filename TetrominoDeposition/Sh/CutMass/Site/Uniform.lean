/- Le Chen. V.4. Choose the powers and the event before seeing
any of the priced lists. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Increment
public import TetrominoDeposition.Shells.Selected.RallyWindow
public import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

open Shells.Variables (Scales)

universe u

private lemma clean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) {E F : Set Ω} {a b : ℝ}
    (he : P.real Eᶜ ≤ a) (hf : P.real Fᶜ ≤ b) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ a+b ∧
      ∀ ω ∈ G, good (N ω) ∧ ω ∈ E ∧ ω ∈ F := by
  let bad := {ω | ¬(good (N ω) ∧ ω ∈ E ∧ ω ∈ F)}
  refine ⟨(toMeasurable P bad)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,Measure.real,measure_toMeasurable]
    refine le_trans (b := P.real (Eᶜ ∪ Fᶜ)) ?_ ((measureReal_union_le _ _).trans (add_le_add he hf))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [Cell.search_event hn] with ω hω hb
    by_cases h : ω ∈ E
    · exact .inr fun k => hb ⟨hω.1,h,k⟩
    · exact .inl h
  · intro ω h
    exact not_not.mp fun hw => h (subset_toMeasurable P bad hw)

lemma uniform
    (hshift : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ i, Clocks P (fun ω => shift i (N ω)))
    (hflat : ∀ (i x : ℤ) (n : Counts) (T : Time), flatPay (shift i n) T x = flatPay n T (x+i)) :
    SiteFromMeetings.{u} := by
  intro hq9 hmeet g S hg hp κ hk
  obtain ⟨⟨_,_,C,_,_,_,hC,hf,_⟩,_⟩ := hq9
  obtain ⟨θ,γ,D,T₁,hθ,hγ,hD,h₁,hv⟩ :=
    hmeet g S hg hp 2 (κ/2) one_le_two ⟨half_pos hk.1,by linarith [hk.2]⟩
  let e := κ/2*S.a
  have he : 0 < e := mul_pos (half_pos hk.1) hp.a_pos
  let q := max 1 (3/e)
  have hq : 1 ≤ q := le_max_left _ _
  have heq : 3 ≤ e*q := by rw [mul_comm]; exact (div_le_iff₀ he).mp (le_max_right _ _)
  have hR := zero_lt_one.trans_le hp.R_ge
  have hc := hC q hq
  let K := 3*(4*C q*S.R)^q
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (Selected.Rally.window hp hk hθ)
  refine ⟨e/2,min γ 1,D+K,max T₀ T₁,half_pos he,lt_min hγ zero_lt_one,add_pos hD hK,
    h₁.trans (le_max_right _ _),?_⟩
  intro T ht Ω _ P _ N hn
  obtain ⟨ht₀,ht₁⟩ := max_le_iff.mp ht
  obtain ⟨ht',hA,hB,hw,hs,hr,hslack⟩ := hT₀ T ht₀
  have htpos : 0 < T := zero_lt_one.trans_le ht'
  let W := S.W ((T : ℝ)^(1-κ))
  obtain ⟨B,hband⟩ := band_exists (W := W) (sq_nonneg _)
  obtain ⟨E,_,hE,hme⟩ := hv T ht₁ B (fun i => (hband.1 i).trans hw) Ω P N hn
  let F := {ω | ∀ i : ℤ, |(i : ℝ)| ≤ W →
    |flatPay (N ω) T i - flatPay (N ω) T 0| ≤ S.B ((T : ℝ)^(1-κ/2))/4}
  have hF : P.real Fᶜ ≤ K*(T : ℝ)^(-(1:ℝ)) :=
    oscillation (f := fun i ω => flatPay (N ω) T i - flatPay (N ω) T 0)
      hA hB hc hR ht' hq heq hr hw (increments hf hn (hshift Ω P N hn) hflat htpos hq hc hA)
  obtain ⟨G,hm,hG,hgood⟩ := clean hn hE hF
  refine ⟨G,hm,hG.trans ?_,?_⟩
  · rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht'
        (neg_le_neg (min_le_left γ 1))) hD.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht'
        (neg_le_neg (min_le_right γ 1))) hK.le)
  · intro ω hω
    obtain ⟨h,h₁,h₂⟩ := hgood ω hω
    exact route h hband h₂ hslack hs (hme ω h₁)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
