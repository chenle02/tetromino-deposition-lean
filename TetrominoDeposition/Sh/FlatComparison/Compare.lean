/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.FlatComparison.Uniform
public import TetrominoDeposition.Sh.AnchorExchangeTarget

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

def CompareAt {Ω : Type u} [MeasurableSpace Ω] (S : Scales) (P : Measure Ω)
    (N : Ω → Counts) (n : ℕ) (ρ a b₀ E : ℝ) : Prop :=
  ∀ l h : Ordered.Offers, l.allowed n (S.W n) a → h.allowed n (S.W n) a →
    let T := Swap.horizon ρ n
    RightLaw P N T.toNNReal (ofOffers l) l.j 0 ∧
    |(Swap.table P N b₀ n T ρ l).x - (Swap.table P N b₀ n T ρ h).x| ≤ E

/-- Uniform over the realization, using the algebra of
Gaussian.FlatProof.x_diff_bound at the common horizon. -/
lemma compare {S : Scales} {v : ℝ → ℝ} {ρ g b₀ : ℝ}
    (hR : AnchorRightSite.{u}) (hB : AnchorCutMass.{u})
    (hv : Cuts.Speed.{u} v) (hS : S.Physical v) (hz : ρ ∈ Ioo 0 (1/2))
    (ha : g ∈ Ioc 0 (eta S * ρ / 8)) (hU : Swap.Estimate.{u} S b₀ ρ ρ g) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → CompareAt S P N n ρ g b₀ (C * (n : ℝ)^(-σ)) := by
  obtain ⟨c,C₀,C₁,hc,hC₀,hC₁,he⟩ := control hR hB hv hS hz ha
  obtain ⟨γ,hγ,hex⟩ := hU
  refine ⟨min (c / 2) γ, 2 * C₁ * C₀ + 18, lt_min (by positivity) hγ, by positivity, ?_⟩
  filter_upwards [he, hex, eventually_ge_atTop 1] with n hm hex_ev hn1
  intro Ω _ P _ N hN l h hl hh
  let ζ := ρ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hnR
  have hd_c : min (c / 2) γ ≤ c / 2 := min_le_left _ _
  have hd_g : min (c / 2) γ ≤ γ := min_le_right _ _
  have rpow_c : (n : ℝ) ^ (-(c / 2)) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_c])
  have rpow_g : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_g])

  obtain ⟨hr1,hx1u,hy1⟩ := hm Ω P N hN l hl
  obtain ⟨hr2,hx2u,hy2⟩ := hm Ω P N hN h hh
  have hex2 := (hex_ev Ω P N hN l h hl hh).2
  set T : ℝ := (n : ℝ) ^ (1 + ζ)
  set x₁ := (Swap.table P N b₀ n T ρ l).x
  set x₂ := (Swap.table P N b₀ n T ρ h).x
  set y₁ := (Swap.table P N b₀ n T ρ l).y
  set y₂ := (Swap.table P N b₀ n T ρ h).y
  have hx1 : 0 ≤ x₁ := hr1.2.2.2.2.1
  have hx2 : 0 ≤ x₂ := hr2.2.2.2.2.1
  have hterm₁ : |x₁ * (1 - y₂)| ≤ (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) := by
    rw [abs_mul, abs_of_nonneg hx1]
    exact mul_le_mul hx1u hy2 (abs_nonneg _) (by positivity)
  have hterm₂ : |x₂ * (1 - y₁)| ≤ (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) := by
    rw [abs_mul, abs_of_nonneg hx2]
    exact mul_le_mul hx2u hy1 (abs_nonneg _) (by positivity)
  have hprod : (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) =
      (C₁ * C₀) * (n : ℝ) ^ (-(c / 2)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hn0]
    congr 2
    ring
  rw [hprod] at hterm₁ hterm₂
  have hid : x₁ - x₂ = (x₁ * y₂ - y₁ * x₂) + (x₁ * (1 - y₂) - x₂ * (1 - y₁)) := by ring
  have habs : |x₁ - x₂| ≤ |x₁ * y₂ - y₁ * x₂| + (|x₁ * (1 - y₂)| + |x₂ * (1 - y₁)|) := by
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa [sub_eq_add_neg] using abs_add_le (x₁ * (1 - y₂)) (-(x₂ * (1 - y₁)))
  have hex2' : |x₁ * y₂ - y₁ * x₂| ≤ 18 * (n : ℝ) ^ (-γ) := hex2
  refine ⟨hr1,?_⟩
  calc |x₁ - x₂|
      ≤ 18 * (n : ℝ) ^ (-γ) + ((C₁ * C₀) * (n : ℝ) ^ (-(c / 2)) + (C₁ * C₀) * (n : ℝ) ^ (-(c / 2))) := by
        linarith only [habs, hex2', hterm₁, hterm₂]
    _ ≤ 18 * (n : ℝ) ^ (-(min (c / 2) γ)) +
          ((C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ)) + (C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left rpow_g (by norm_num))
          (add_le_add (mul_le_mul_of_nonneg_left rpow_c (by positivity))
            (mul_le_mul_of_nonneg_left rpow_c (by positivity)))
    _ = (2 * C₁ * C₀ + 18) * (n : ℝ) ^ (-(min (c / 2) γ)) := by ring

end TetrominoDeposition.Sh.FlatComparison
