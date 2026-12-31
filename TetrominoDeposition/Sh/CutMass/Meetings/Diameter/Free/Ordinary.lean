/- Le Chen. IV.3. Intersect the motion and slab events as in CostsFromSlab. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Control
public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Marginal
public import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.Tactic.Positivity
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

/-- A single range and absolute cost estimate on every long piece.
The bound is uniform even in the number of starting sites. -/
lemma ordinary (slab : AnchorSlabCosts.{u}) (motion : FreeMotion.{u})
    (g : ℝ → ℝ) (S : Scales) (hg : Speed.{u} g) (hs : S.Physical g) (D κ ε α : ℝ)
    (hD : 1 ≤ D) (hκ : κ ∈ Ioo (0 : ℝ) (1/2)) (hε : 0 < ε) (hα : 0 < α)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    ∃ A₀ t₀ : ℝ, ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ A : Sources,
      (∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) →
      ∃ E : Set Ω, P.real Eᶜ ≤ A₀ * (T:ℝ)^(-α) ∧
        ∀ ω ∈ E, ∀ p, Near T A (S.B ((T:ℝ)^(1-κ))) (N ω) p →
          Ramp.RangeCost S (g 0) ((T:ℝ)^(1-κ)) ((T:ℝ)^ε) p := by
  obtain ⟨B₀,_,hsl⟩ := (slab g S hg hs).2
  obtain ⟨F,K,k,hf,hK,_,hslab⟩ := hsl (1/8) (by constructor <;> norm_num)
  obtain ⟨C,p,L,hC,hp,hL,_,hm⟩ := motion g S hg hs
  have hb : 0 < 1-κ := by linarith [hκ.2]
  have hk₀ := zero_lt_one.trans_le hK
  have hc₀ := zero_lt_one.trans_le hC
  have hrd := ready hs hf hα hD hb (sub_le_self _ hκ.1.le)
    hc₀ (zero_le_one.trans hp) (zero_le_one.trans hL) hk₀ hε k
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hrd.and
    ((Costs.absorb hα hD hb hk₀ (Nat.cast_nonneg k) hε).and
      (Costs.absorb hα hD hb (show 0 < 2*C by positivity) (zero_le_one.trans hp) hε)))
  refine ⟨C+K,t,?_⟩
  intro T hT A hA
  obtain ⟨hr,hcost,hmove⟩ := ht _ hT
  rw [Real.rpow_natCast] at hcost
  have hT₁ := hs.t₀_ge.trans hr.big
  have hT₀ := zero_lt_one.trans_le hT₁
  let y := α * Real.log T
  obtain ⟨E,_,he,hmot⟩ := hm T hr.big y hr.tail Ω P N hn
  obtain ⟨U,_,hl,hu,hx⟩ := hslab T hT₁ (-(T:ℝ)) 0 y hr.tail Ω P N hn
  obtain ⟨G,_,hb',hc⟩ := marginal hn hl hu hx
  refine ⟨{ω | good (N ω) ∧ ω ∈ E ∧ ω ∈ G},?_,?_⟩
  · refine le_trans (b := P.real (Eᶜ ∪ Gᶜ)) ?_
      (((measureReal_union_le _ _).trans (add_le_add he hb')).trans_eq ?_)
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [Cell.search_event hn] with ω hω h
      by_cases hi : ω ∈ E
      · exact .inr fun hj => h ⟨hω.1,hi,hj⟩
      · exact .inl hi
    · rw [← add_mul,Real.rpow_def_of_pos hT₀]
      unfold y
      rw [mul_comm α,mul_neg]
  rintro ω ⟨hw,h₁,h₂⟩ q hq
  have hm' : Motion S T (N ω) ((T:ℝ)^(D+1)) ((T:ℝ)^(1-κ)) C (ell α D (1-κ) T) p :=
    hmot ω h₁ _ _ hr.window hr.scale hr.motion
  exact control hs hf hk₀ hr hcost hmove hw hm' (hc ω h₂) hA hq

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
