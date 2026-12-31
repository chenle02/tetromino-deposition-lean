/-
Le Chen. T:sh-order, I15a. Difference of the two prices. Book, Chapter 20. Adapted from
Sh/FlatComparison/Compare.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightFlatMixedProofMass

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

def CompareAt {Ω : Type u} [MeasurableSpace Ω] (S : Scales) (P : Measure Ω)
    (N : Ω → Counts) (n : ℕ) (ζ a E : ℝ) : Prop :=
  ∀ l h : Ordered.Offers, l.allowed n (S.W n) a → h.allowed n (S.W n) a →
    let d := sample ζ a n l
    let e := sample ζ a n h
    Priced P N d → Priced P N e → |x P N d - x P N e| ≤ E

/-- Separate the two marginal errors from the determinant.
The common exponent is the smaller of the determinant saving and
half the late saving. -/
lemma price_comparison {S : Scales} {ζ a P₅ : ℝ} (hy₀ : IntegratedMeeting.{u})
    (b4 : MassBound.{u} S 4 (1/4) P₅) (hz : ζ ∈ Ioo 0 (1/2))
    (ha : a ∈ Icc 0 (eta S / 4)) (hlate : a ≤ eta S * ζ / 8)
    (h14 : Determinant.{u} S ζ a) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → CompareAt S P N n ζ a (C * (n : ℝ)^(-σ)) := by
  obtain ⟨c,C₀,C₁,hc,hC₀,hC₁,he⟩ := control hy₀ b4 hz ha hlate
  obtain ⟨γ,E,hγ,hE,hex⟩ := h14
  refine ⟨min (c / 2) γ, 2 * C₁ * C₀ + E, lt_min (by positivity) hγ, by positivity, ?_⟩
  filter_upwards [he, hex, eventually_ge_atTop 1] with n hm hex_ev hn1
  intro Ω _ P _ N hN l h hl hh d e pd pe
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hnR
  have hd_c : min (c / 2) γ ≤ c / 2 := min_le_left _ _
  have hd_g : min (c / 2) γ ≤ γ := min_le_right _ _
  have rpow_c : (n : ℝ) ^ (-(c / 2)) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_c])
  have rpow_g : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_g])

  obtain ⟨hx1u,hy1⟩ := hm Ω P N hN l hl pd
  obtain ⟨hx2u,hy2⟩ := hm Ω P N hN h hh pe
  let x₁ := x P N d
  let x₂ := x P N e
  let y₁ := d.y P N
  let y₂ := e.y P N
  have hx1 : 0 ≤ x₁ := pd.1
  have hx2 : 0 ≤ x₂ := pe.1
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
  have hex2' : |x₁ * y₂ - y₁ * x₂| ≤ E * (n : ℝ) ^ (-γ) := hex_ev Ω P N hN l h hl hh
  calc |x₁ - x₂|
      ≤ E * (n : ℝ) ^ (-γ) + ((C₁ * C₀) * (n : ℝ) ^ (-(c / 2)) + (C₁ * C₀) * (n : ℝ) ^ (-(c / 2))) := by
        linarith only [habs, hex2', hterm₁, hterm₂]
    _ ≤ E * (n : ℝ) ^ (-(min (c / 2) γ)) +
          ((C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ)) + (C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left rpow_g hE.le)
          (add_le_add (mul_le_mul_of_nonneg_left rpow_c (by positivity))
            (mul_le_mul_of_nonneg_left rpow_c (by positivity)))
    _ = (2 * C₁ * C₀ + E) * (n : ℝ) ^ (-(min (c / 2) γ)) := by ring

end TetrominoDeposition.Sh.Upright.FlatSubtraction
