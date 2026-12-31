/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import TetrominoDeposition.Sh.CutMassTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts
open Shells.Variables (Scales)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma price_le (d : Cuts.Data) (h : RightLaw P N d.T d.A d.j d.r)
    {K : ℝ} (hb : Bound P (fun ω => d.mass (N ω) univ) 1 K) :
    x P N d.T d.A d.j d.r ≤ K := by
  let _ : SFinite (Exchange.cuts 1 d.T) := by unfold Exchange.cuts; infer_instance
  let X := fun ω o => Vacancy.X (N ω) d.T d.A d.right o
  let Y := fun ω o => Vacancy.Y (N ω) d.T d.A d.right o
  have hx : Integrable (Function.uncurry X) (P.prod (Exchange.cuts 1 d.T)) :=
    h.2.2.1.swap
  have hy : Integrable (Function.uncurry Y) (P.prod (Exchange.cuts 1 d.T)) :=
    h.2.2.2.1.swap
  have he : x P N d.T d.A d.j d.r = ∫ ω, ∫ o, X ω o ∂Exchange.cuts 1 d.T ∂P :=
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
  unfold Y Vacancy.Y
  split_ifs <;> norm_num

def sample (ζ a : ℝ) (n : ℕ) (l : Ordered.Offers) : Cuts.Data :=
  ⟨n, ((n : ℝ)^(1+ζ)).toNNReal, a, ofOffers l, l.j, 0⟩

lemma allowed {S : Scales} {ζ a : ℝ} {n : ℕ} {l : Ordered.Offers}
    (hn : 1 ≤ n) (hz : ζ ∈ Ioo 0 (1/2)) (ha : a ∈ Icc 0 (eta S/4))
    (hl : l.allowed n (S.W n) a) : (sample ζ a n l).Allowed S 4 (1/4) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Data.Allowed
  simp only [sample, ofOffers, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine ⟨h,?_,?_,ha,hl.1,fun i => ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ) ≤ 1 + ζ by linarith [hz.1])
  · exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hz.2])
  · convert (hl.2 i).2.1 using 1
    ring

end TetrominoDeposition.Sh.FlatComparison
