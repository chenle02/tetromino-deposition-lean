/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/SiteTest.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteLevels

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical Cell.SpatialTest Cell.Competition
open IntegerContacts (continuation)
open Cell (ClockField fieldOf)
open Cell.Redraw (gate)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts}

/-- The cost of one test of level l, as a sum over the levels above it. -/
lemma site_test_cost (hm : MarkedClocks 1 μ N (fun _ => full)) {om K c Cr cr C₃ c₃ c₀ : ℝ}
    (hom1 : om < 1) (hK : 1 ≤ K) (hc : 0 < c) (hC₃ : 0 < C₃) (hc₃ : 0 < c₃) (hc₀ : 0 < c₀)
    (hCr : 0 < Cr)
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |continuation (N ω) a j - continuation (N ω) a ζ|) →
          ∃ e, fieldOf (N ω) full ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) full ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    (hlev : ∀ (ζ : ℤ) (l J : ℕ),
      3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      C₃ * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))))
    {t s r : Time} (hs0 : 0 < s) (hrs : r ≤ s) (hst : s ≤ t) (n : ℕ) (a i : ℤ)
    {h : ℝ} (ζ : ℤ) (l : ℕ) (hl : c₀ * h ≤ (2:ℝ)^l) {G F : Set ClockField} (hG : MeasurableSet G)
    (hF : IsLocal (box r (K * 2^l).toNNReal ζ (K * 2^l)) F)
    (hFp : μ {w | fieldOf (N w) full ∈ F} ≤ ENNReal.ofReal (K * Real.exp (-(c * lvX om l)))) :
    (∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F},
        siteWeight (N w) t s n a h i ∂μ) ≤
      ∑' lam : ℕ, if l ≤ lam then
        2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
          ∫⁻ w in gate N (fun _ => full) s G,
            siteWeight (N w) t s n a ((1/c₀ + 2540*K) * 2^lam) i ∂μ)
      else 0 := by
  have hρ : 1 ≤ K * 2^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  obtain ⟨Φ,hΦ0,-,hΦp,hmain⟩ := site_levels hm pathMaxima scoreMaxima hRange hs0 hrs hst ζ hρ hF
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  have cmp : ∀ (C' c' X : ℝ), C' ≤ max C₃ K → min c₃ c ≤ c' → 0 ≤ X →
      C' * Real.exp (-(c' * X)) ≤ max C₃ K * Real.exp (-(min c₃ c * X)) := by
    intro C' c' X h₁ h₂ hX
    have h₃ : Real.exp (-(c' * X)) ≤ Real.exp (-(min c₃ c * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h₁ h₃ (Real.exp_pos _).le hC₄.le
  have pJ : ∀ J, μ {w | fieldOf (N w) full ∈ Φ J} ≤
      ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J)))) := by
    intro J
    cases J with
    | zero =>
      rw [hΦ0, Nat.mul_zero, Nat.add_zero]
      have := lvX_one hom1 l
      exact hFp.trans (ENNReal.ofReal_le_ofReal
        (cmp K c (lvX om l) (le_max_right _ _) (min_le_right _ _) (by linarith)))
    | succ J =>
      have := lvX_one hom1 (l + 9*(J+1))
      refine (hΦp J).trans ((ofReal_level _ (Real.exp_pos _).le J
        (fun j e => Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))))
        (fun j e => (mul_pos hCr (Real.exp_pos _)).le)).le.trans
        (ENNReal.ofReal_le_ofReal ((hlev ζ l J).trans
          (cmp C₃ c₃ _ (le_max_left _ _) (min_le_left _ _) (by linarith)))))
  have hs : ∑' J, μ {w | fieldOf (N w) full ∈ Φ J} ≠ ∞ := by
    have sm : Summable fun J : ℕ => max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J))) :=
      (lvX_summable hom1 hc₄ l).mul_left _
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum pJ).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun J => (mul_pos hC₄ (Real.exp_pos _)).le) sm).symm)
  have split := Replay.largest_integral μ (fun J => {w | fieldOf (N w) full ∈ Φ J})
    (gate N (fun _ => full) s G) (fun w => siteWeight (N w) t s n a h i) hs
  rw [hΦ0] at split
  refine split.trans ?_
  let g : ℕ → ℝ≥0∞ := fun lam => if l ≤ lam then
    2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
      ∫⁻ w in gate N (fun _ => full) s G,
        siteWeight (N w) t s n a ((1/c₀ + 2540*K) * 2^lam) i ∂μ) else 0
  have hh : h ≤ (2:ℝ)^l / c₀ := by
    rw [le_div_iff₀ hc₀]; linarith [mul_comm c₀ h]
  have step : ∀ J, (∫⁻ w in {w | w ∈ {w | fieldOf (N w) full ∈ Φ J} ∩
      {x | ∀ J', J < J' → x ∉ {w | fieldOf (N w) full ∈ Φ J'}} ∧ w ∈ gate N (fun _ => full) s G},
        siteWeight (N w) t s n a h i ∂μ) ≤ g (l + 9*J) := by
    intro J
    refine (hmain J G hG n a i h).trans ?_
    simp only [g, Nat.le_add_right, ↓reduceIte]
    refine mul_le_mul' le_rfl (mul_le_mul' (pJ J) (lintegral_mono fun w =>
      site_mono _ t s n a i ?_))
    have h₁ := lvLoss_le hρ J
    rw [lvRad_pow] at h₁
    have h₂ : (2:ℝ)^l ≤ 2^(l + 9*J) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have h₃ : h ≤ (2:ℝ)^(l + 9*J) / c₀ := hh.trans (div_le_div_of_nonneg_right h₂ hc₀.le)
    calc h + lvLoss (K * 2^l) J ≤ (2:ℝ)^(l + 9*J) / c₀ + 2540 * (K * 2^(l + 9*J)) :=
          add_le_add h₃ h₁
      _ = (1/c₀ + 2540*K) * 2^(l + 9*J) := by ring
  have inj : Injective fun J : ℕ => l + 9*J := fun J₁ J₂ e => by
    have e' : l + 9*J₁ = l + 9*J₂ := e
    omega
  exact (tsum_le_tsum step).trans (tsum_comp_le_tsum_of_injective inj g)

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
