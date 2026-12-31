/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.FlatComparison.Mass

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

variable {S : Scales} {ζ a : ℝ}

/-- One threshold for both B4 projections and the B1 price law. -/
lemma control (hR : AnchorRightSite.{u}) (hB : AnchorCutMass.{u}) {g : ℝ → ℝ}
    (hv : Cuts.Speed.{u} g) (hS : S.Physical g) (hz : ζ ∈ Ioo 0 (1/2))
    (ha : a ∈ Ioc 0 (eta S * ζ / 8)) :
    ∃ c C₀ C₁ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ l : Ordered.Offers, l.allowed n (S.W n) a →
          let T := ((n : ℝ)^(1+ζ)).toNNReal
          RightLaw P N T (ofOffers l) l.j 0 ∧
          x P N T (ofOffers l) l.j 0 ≤ C₁ * (n : ℝ)^(c/2) ∧
          |1 - y P N T (ofOffers l) l.j 0| ≤ C₀ * (n : ℝ)^(-c) := by
  obtain ⟨_,_,hr⟩ := hR
  obtain ⟨_,_,K,_,hk⟩ := hB g S hv hS 4 (1/4) (by norm_num) (by norm_num)
  obtain ⟨_,_,_,hm⟩ := hk K le_rfl
  obtain ⟨c,hc,_,C₀,n₀,hC₀,_,hy⟩ := hm.2.2.2 ζ hz
  obtain ⟨C₁,n₁,hC₁,_,hx⟩ := hm.1 1 (c/2) le_rfl (by positivity)
  refine ⟨c,C₀,C₁,hc,hC₀,hC₁,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop n₀,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop n₁] with n hn h₀ h₁
  intro Ω _ P _ N hN l hl T
  let d := sample ζ a n l
  have he : 0 < eta S := lt_min hS.a_pos (by linarith [hS.b_lt])
  have had : d.Allowed S 4 (1/4) := allowed hn hz ⟨ha.1.le,
    ha.2.trans (by nlinarith [mul_lt_mul_of_pos_left hz.2 he])⟩ hl
  have late : d.LateRegime S ζ :=
    ⟨Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _),ha.2⟩
  have ht : 0 < T := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have law := (hr Ω P N hN T ht (ofOffers l) 0).1 l.j (fun i => (hl.2 i).1)
  have gy := hy Ω P N hN d h₀ had late
  refine ⟨law,price_le d law (hx Ω P N hN d h₁ had).2,?_⟩
  change 1 - C₀ * (n : ℝ)^(-c) ≤ y P N T (ofOffers l) l.j 0 ∧
    y P N T (ofOffers l) l.j 0 ≤ 1 at gy
  rw [abs_of_nonneg (sub_nonneg.mpr gy.2)]
  linarith [gy.1]

end TetrominoDeposition.Sh.FlatComparison
