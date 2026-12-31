/-
Le Chen. T:sh-order, I15a. Full price and meeting bounds. Book, Chapter 20. Adapted from
Sh/FlatComparison/{Mass,Uniform}.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Cuts
open Shells.Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def sample (ζ a : ℝ) (n : ℕ) (l : Ordered.Offers) : Cuts.Data :=
  ⟨n, ((n : ℝ)^(1+ζ)).toNNReal, a, l⟩

lemma allowed {S : Scales} {ζ a : ℝ} {n : ℕ} {l : Ordered.Offers}
    (hn : 1 ≤ n) (hz : ζ ∈ Ioo 0 (1/2)) (ha : a ∈ Icc 0 (eta S/4))
    (hl : l.allowed n (S.W n) a) : (sample ζ a n l).Allowed S 4 (1/4) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Data.Allowed
  simp only [sample, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine ⟨h,?_,?_,ha,hl.1,fun i => ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ) ≤ 1 + ζ by linarith [hz.1])
  · exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hz.2])
  · convert (hl.2 i).2.1 using 1
    ring

/-- B1 gives both properties on the sorted experiments. We only
use the determinant and the mass bound on those experiments. -/
def Priced (P : Measure Ω) (N : Ω → Counts) (d : Cuts.Data) : Prop :=
  0 ≤ x P N d ∧ Integrable (Function.uncurry (priceCut N d.H d.list))
    ((Exchange.cuts 1 d.H).prod P)

lemma price_le (d : Cuts.Data) (hx₀ : Priced P N d)
    (hy₀ : Integrable (Function.uncurry (meetingCut N d.H d.list))
      ((Exchange.cuts 1 d.H).prod P))
    {K : ℝ} (hb : NormBound P (fun ω => d.mass (N ω) univ) 1 K) :
    x P N d ≤ K := by
  let _ : SFinite (Exchange.cuts 1 d.H) := by unfold Exchange.cuts; infer_instance
  let X := fun ω o => priceCut N d.H d.list o ω
  let Y := fun ω o => meetingCut N d.H d.list o ω
  have hx : Integrable (Function.uncurry X) (P.prod (Exchange.cuts 1 d.H)) :=
    hx₀.2.swap
  have hy : Integrable (Function.uncurry Y) (P.prod (Exchange.cuts 1 d.H)) :=
    hy₀.swap
  have he : x P N d = ∫ ω, ∫ o, X ω o ∂Exchange.cuts 1 d.H ∂P :=
    (integral_integral_swap hx).symm
  obtain ⟨hm,hk⟩ := hb
  rw [ENNReal.ofReal_one] at hm hk
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hk
  rw [he]
  refine le_trans (integral_mono_ae hx.integral_prod_left (hm.integrable le_rfl).norm ?_) hk
  filter_upwards [hx.prod_right_ae,hy.prod_right_ae] with ω h₁ h₂
  rw [Data.mass,Measure.restrict_univ,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  apply integral_mono h₁ (h₁.add h₂)
  intro o
  change X ω o ≤ X ω o + Y ω o
  apply le_add_of_nonneg_right
  unfold Y meetingCut Bar.meetCount
  split_ifs <;> norm_num

/-- Fix the late saving before asking for the total mass at half
that power. One threshold then works for all clock models and lists. -/
lemma control {S : Scales} {ζ a P₅ : ℝ} (hy₀ : IntegratedMeeting.{u})
    (b4 : MassBound.{u} S 4 (1/4) P₅) (hz : ζ ∈ Ioo 0 (1/2))
    (ha : a ∈ Icc 0 (eta S / 4)) (hlate : a ≤ eta S * ζ / 8) :
    ∃ c C₀ C₁ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ l : Ordered.Offers, l.allowed n (S.W n) a →
          let d := sample ζ a n l
          Priced P N d → x P N d ≤ C₁ * (n : ℝ)^(c/2) ∧
          |1 - d.y P N| ≤ C₀ * (n : ℝ)^(-c) := by
  obtain ⟨c,hc,⟨C₀,n₀,hC₀,_,hy⟩,_⟩ := b4.late ζ hz
  obtain ⟨C₁,n₁,hC₁,_,hx⟩ := b4.total 1 (c/2) le_rfl (by positivity)
  refine ⟨c,C₀,C₁,hc,hC₀,hC₁,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop n₀,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop n₁] with n hn h₀ h₁
  intro Ω _ P _ N hN l hl d hpr
  have had : d.Allowed S 4 (1/4) := allowed hn hz ha hl
  have late : d.LateRegime S ζ :=
    ⟨Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _),hlate⟩
  have ht : 0 < d.H := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hiy := (hy₀ Ω P N hN d.H ht l fun i => (hl.2 i).1).2.1
  have gy := (hy d h₀ had Ω P N hN late).2
  refine ⟨price_le d hpr hiy (hx d h₁ had Ω P N hN).2,?_⟩
  change 1 - C₀ * (n : ℝ)^(-c) ≤ d.y P N ∧ d.y P N ≤ 1 at gy
  rw [abs_of_nonneg (sub_nonneg.mpr gy.2)]
  linarith [gy.1]

end TetrominoDeposition.Sh.Upright.FlatSubtraction
