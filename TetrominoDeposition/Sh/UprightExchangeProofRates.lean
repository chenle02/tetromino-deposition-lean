/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. The rates of one list. The exponent of the
restored mass does not depend on the exponent allowed for the total mass. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofRow

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Graphical (Counts Clocks)
open Exchange (bulk)
open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)
open Upright.Refill (CapBound Regime Retain cap)

universe u

variable {S : Scales} {g : ℝ → ℝ} {c₁ ρ ζ a b₀ : ℝ} {n : ℕ}

/-- The data in the determinant. -/
def experimentAt (n : ℕ) (ζ a : ℝ) (l : Ordered.Offers) : Cuts.Data :=
  ⟨n,((n:ℝ) ^ (1 + ζ)).toNNReal,a,l⟩

lemma hor_eq (ζ a : ℝ) (l : Ordered.Offers) :
    ((experimentAt n ζ a l).H : ℝ) = (n:ℝ) ^ (1 + ζ) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma eta_pos (hs : S.Physical g) : 0 < eta S :=
  lt_min hs.a_pos (by linarith [hs.b_lt])

/-- The range of J3 lies in the range of R1. -/
lemma regime (hs : S.Physical g) (hr : Range S c₁ ρ ζ a) (hn : 1 ≤ (n:ℝ))
    {l : Ordered.Offers} (hl : l.allowed n (S.W n) a) :
    Regime S ρ ζ (experimentAt n ζ a l) := by
  have he := eta_pos hs
  have h₁ : ζ < 1/2 := hr.2.1.2.trans_lt (lt_min_iff.mp hr.1.2).1
  have h₀ := hr.2.1.1
  have hz : a ≤ eta S * (ζ/8) :=
    hr.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
  have hρ : a ≤ eta S * (ρ/16) :=
    hr.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le)
  refine ⟨⟨hn,?_,?_,⟨hr.2.2.1.le,?_⟩,hl.1,fun k => ⟨(hl.2 k).1,?_,(hl.2 k).2.2⟩⟩,
    ⟨hor_eq ζ a l,?_⟩,?_⟩
  · rw [hor_eq]
    exact Real.self_le_rpow_of_one_le hn (by linarith)
  · rw [hor_eq]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · change a ≤ eta S / 4
    nlinarith
  · refine le_trans (le_of_eq ?_) (hl.2 k).2.1
    change 1/4 * (n:ℝ)^(-a) * S.W n = _
    ring
  · change a ≤ eta S * ζ / 8
    linarith
  · change a ≤ eta S * ρ / 16
    linarith

/-- The row of one list, for all realizations at once. -/
theorem rows (U : PriceUnits) (hs : S.Physical g) {P₅ : ℝ}
    (hB : MassBound.{u} S 4 (1/4) P₅) (hC : CapBound.{u} S b₀)
    (hP : Refill.Positive.{u} S ρ ζ b₀) (hr : Range S c₁ ρ ζ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ l : Ordered.Offers, l.allowed n (S.W n) a →
          Fields P N (experimentAt n ζ a l) (Swap.cap b₀ n) ∧
          Swap.Supply.Row (table P N (experimentAt n ζ a l) ρ (Swap.cap b₀ n))
            ((n:ℝ)^ε) ((n:ℝ)^(-δ)) := by
  obtain ⟨C,c,n₁,hC₀,hc,-,hret⟩ := hP.1
  obtain ⟨D,n₂,hD,-,hcap⟩ := hC 1 1 le_rfl one_pos
  have hm := lt_min (one_pos (α := ℝ)) hc
  refine ⟨min 1 c / 2,by positivity,fun ε hε => ?_⟩
  obtain ⟨E,n₃,hE,-,htot⟩ := hB.total 1 (ε/2) le_rfl (half_pos hε)
  have hu : -c < -(min 1 c / 2) := by linarith [min_le_right 1 c]
  have hv : -(1:ℝ) < -(min 1 c / 2) := by linarith [min_le_left 1 c]
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop n₁,
    hn.eventually_ge_atTop n₂,hn.eventually_ge_atTop n₃,
    hn.eventually (Ordered.absorb_power (2*C) hu),hn.eventually (Ordered.absorb_power (2*D) hv),
    hn.eventually (Ordered.absorb_power E (half_lt_self hε))] with n h₁ hn₁ hn₂ hn₃ ha hb he
  intro Ω _ P _ N hN l hl
  let d := experimentAt n ζ a l
  have hreg : Regime S ρ ζ d := regime hs hr h₁ hl
  obtain ⟨F,hF⟩ := hret Ω P N hN d hn₁ hreg
  obtain ⟨t₁,t₂⟩ := htot d hn₃ hreg.1 Ω P N hN
  obtain ⟨-,l₂⟩ := hcap d hn₂ hreg.1 Ω P N hN (Swap.cap b₀ n) le_rfl
  obtain ⟨i₁,m₁⟩ := norm_one t₂
  obtain ⟨-,m₂⟩ := norm_one l₂
  have hH : 0 < (d.H:ℝ) := zero_lt_one.trans_le (h₁.trans hreg.1.2.1)
  have hL : 0 < Swap.cap b₀ n := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hf : Fields P N d (Swap.cap b₀ n) := fields U hN hH hL t₁ i₁
  refine ⟨hf,?_⟩
  have hR : 0 ≤ C * (n:ℝ)^(-c) := by positivity
  have ho : Refill.mass P N d ((bulk d.n d.H ρ)ᶜ ×ˢ univ) ≤ ENNReal.ofReal (C * (n:ℝ)^(-c)) :=
    (measure_mono (fun p (hp : p ∈ (bulk d.n d.H ρ)ᶜ ×ˢ univ) =>
      (Or.inl hp.1 : p ∈ Refill.Discard ρ N d F))).trans hF.2.2.1
  have hrow := make_row hf (ρ := ρ) (m₁.trans he) m₂ hR ho
  refine ⟨hrow.1,hrow.2.1,hrow.2.2.1,hrow.2.2.2.1,hrow.2.2.2.2.1,hrow.2.2.2.2.2.trans ?_⟩
  change C * (n:ℝ)^(-c) + D * (n:ℝ)^(-(1:ℝ)) ≤ _
  linarith

end TetrominoDeposition.Sh.Upright.Matching.Supply
