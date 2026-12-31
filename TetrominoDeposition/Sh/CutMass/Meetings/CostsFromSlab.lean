/- Le Chen. V.2. The loss of an arbitrary power on every long piece. The event intersection
follows Site/Uniform.lean (clean). -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Marginal
public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Path
public import TetrominoDeposition.Cell.ScoreFieldLaw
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
open Sh.SlabCost (cost)

universe u

namespace Costs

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

/-- The exponent α can be fixed before the horizon and the source list. -/
theorem pieces (slab : AnchorSlabCosts.{u}) (motion : FreeMotion.{u})
    (g : ℝ → ℝ) (S : Scales) (hg : Speed.{u} g) (hs : S.Physical g) (D κ ε α : ℝ)
    (hD : 1 ≤ D) (hκ : κ ∈ Ioo (0 : ℝ) (1/2)) (hε : 0 < ε) (hα : 0 < α) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
        ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T : ℝ)^D) →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * (T : ℝ)^(-α) ∧
              ∀ ω ∈ E, ∀ p, Near T A (S.B ((T : ℝ)^(1-κ))) (N ω) p →
                ∀ a b, p.On none a → p.On none b → (T : ℝ)^(1-κ) ≤ time b - time a →
                  cost (g 0) (p.restrict a b) ≤ (T : ℝ)^ε * S.B (time b - time a) := by
  obtain ⟨B₀,_,hsl⟩ := (slab g S hg hs).2
  obtain ⟨F,K,k,hf,hK,_,hslab⟩ := hsl (1/8) (by constructor <;> norm_num)
  obtain ⟨C,p,L,hC,hp,hL,_,hm⟩ := motion g S hg hs
  have hb : 0 < 1-κ := by linarith [hκ.2]
  have hk₀ := zero_lt_one.trans_le hK
  obtain ⟨t,ht⟩ := eventually_atTop.1 (ready hs hf hα hD hb (sub_le_self _ hκ.1.le)
    (zero_lt_one.trans_le hC) (zero_le_one.trans hp) (zero_le_one.trans hL) hk₀ hε k)
  refine ⟨C+K,max 1 t,by linarith,le_max_left _ _,?_⟩
  intro T hT A hA Ω _ P _ N hn
  have hr := ht _ ((le_max_right _ _).trans hT)
  have hT₁ := hs.t₀_ge.trans hr.big
  have hT₀ := zero_lt_one.trans_le hT₁
  let y := α * Real.log T
  obtain ⟨E,_,he,hmot⟩ := hm T hr.big y hr.tail Ω P N hn
  obtain ⟨U,_,hl,hu,hx⟩ := hslab T hT₁ (-(T:ℝ)) 0 y hr.tail Ω P N hn
  obtain ⟨G,_,hb',hc⟩ := marginal hn hl hu hx
  obtain ⟨H,hH,hpr,hgood⟩ := clean hn he hb'
  refine ⟨H,hH,hpr.trans_eq ?_,?_⟩
  · rw [← add_mul,Real.rpow_def_of_pos hT₀]
    unfold y
    rw [mul_comm α,mul_neg]
  intro ω hω q hq a b ha hb' hh
  obtain ⟨hw,h₁,h₂⟩ := hgood ω hω
  have hmove : Motion S T (N ω) ((T:ℝ)^(D+1)) ((T:ℝ)^(1-κ)) C (ell α D (1-κ) T) p :=
    hmot ω h₁ _ _ hr.window hr.scale hr.motion
  exact piece hs hf hk₀ hr hw hmove (hc ω h₂) hA hq ha hb' hh

end Costs

theorem costsFromSlab : CostsFromSlab.{u} := by
  intro slab motion g S hg hs D κ ε hD hκ hε
  exact Costs.pieces slab motion g S hg hs D κ ε 4 hD hκ hε (by norm_num)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
