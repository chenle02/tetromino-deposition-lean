/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/SiteRedraw.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteTest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical Cell.Competition
open Cell (ClockField fieldOf)
open Cell.Redraw (gate failed TestList)

universe u

/-- Keep the prefix gate, the price and the near site i. The local box
for test q is centred at i + z q and may be far from the charged site. -/
lemma site_redraw (hR : Replay.BarRange.{u}) :
  ∀ ω : ℝ, 0 < ω → ω < 1 → ∀ c₀ K c : ℝ, 0 < c₀ → 1 ≤ K → 0 < c →
    ∃ J D c' : ℝ, 1 ≤ J ∧ 1 ≤ D ∧ 1 / c₀ ≤ D ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ t s : Time, 0 < s → s ≤ t → ∀ (n : ℕ) (a i : ℤ) (h : ℝ), 1 ≤ h →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList P N (fun _ => full) s i ω c₀ K c h lev u z (fun _ => univ) F →
        ∀ G : Set ClockField, MeasurableSet G →
          (∫⁻ p in gate N (fun _ => full) s G ∩
            {p | fieldOf (N p) full ∈ failed s (fun _ => univ) F},
            siteWeight (N p) t s n a h i ∂P) ≤
          ∑' j : ℕ, if h ≤ D * 2^j then
            ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-ω))) *
              (∫⁻ p in gate N (fun _ => full) s G, siteWeight (N p) t s n a (D * 2^j) i ∂P)
            else 0 := by
  intro om hom hom1 c₀ K c hc₀ hK hc
  obtain ⟨Cr,cr,hCr,hcr,hRange⟩ := hR om hom hom1
  obtain ⟨C₃,c₃,hC₃,hc₃,-,hlev⟩ := level_chance hom hom1 hK hCr hcr
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  obtain ⟨J,hJ,habs⟩ := Cell.Competition.count_absorb hom hom1 hK hC₄ hc₄
  have hc₀' : 0 < 1/c₀ := one_div_pos.2 hc₀
  refine ⟨max J 1,1/c₀ + 2540*K,min c₃ c / 2,le_max_right _ _,by linarith,by linarith,
    half_pos hc₄,?_⟩
  intro Ω _ P _ N hN t s hs0 hst n a i h _ lev u z F hTL G hG
  have hm := IntegerContacts.mark_full hN
  obtain ⟨hk,hcount⟩ := hTL
  have hcount' : ∀ j : ℕ, {k | lev k = j}.encard ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) :=
    fun j => by simpa using hcount (fun _ _ => 0) j
  let I : ℕ → ℝ≥0∞ := fun lam => ∫⁻ w in gate N (fun _ => full) s G,
    siteWeight (N w) t s n a ((1/c₀ + 2540*K) * 2^lam) i ∂P
  let p : ℕ → ℝ≥0∞ := fun lam =>
    ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam)))
  -- a failure of the list is a failure of some test
  have s₁ : (∫⁻ w in gate N (fun _ => full) s G ∩
      {w | fieldOf (N w) full ∈ failed s (fun _ => univ) F},
        siteWeight (N w) t s n a h i ∂P) ≤
      ∑' q, ∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F q},
        siteWeight (N w) t s n a h i ∂P := by
    refine (lintegral_mono_set ?_).trans (lintegral_iUnion_le _ _)
    rintro w ⟨hg,q,-,hq⟩
    exact mem_iUnion.2 ⟨q,hg,hq⟩
  have s₂ : ∀ q, (∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F q},
      siteWeight (N w) t s n a h i ∂P) ≤
      ∑' lam : ℕ, if lev q ≤ lam then 2 * (p lam * I lam) else 0 := fun q =>
    site_test_cost hm hom1 hK hc hC₃ hc₃ hc₀ hCr hRange hlev hs0 (tsub_le_self : s - u q ≤ s) hst
      n a i (i + z q) (lev q) (hk q).1 hG (hk q).2.2.1 (hk q).2.2.2
  -- for one level, the number of tests is absorbed by half of the exponent
  have s₃ : ∀ lam : ℕ, ∑' q, (if lev q ≤ lam then 2 * (p lam * I lam) else 0) ≤
      if h ≤ (1/c₀ + 2540*K) * 2^lam then
        ENNReal.ofReal (max J 1 * Real.exp (-(min c₃ c / 2) * ((2 : ℝ)^lam)^(1-om))) * I lam
      else 0 := by
    intro lam
    by_cases hlam : h ≤ (1/c₀ + 2540*K) * 2^lam
    · simp only [hlam, ↓reduceIte]
      have num := habs lam
      refine (Replay.level_count hcount' lam _).trans ?_
      calc (lvCount K lam : ℝ≥0∞) * (2 * (p lam * I lam))
          = ENNReal.ofReal (2 * (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
              (lvCount K lam : ℝ)) * I lam := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
            simp only [p]
            ring
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [neg_mul, ← lvX_eq]
            exact num.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have z₀ : ∀ q, ¬ lev q ≤ lam := by
        intro q hq
        refine hlam ?_
        have h₁ := (hk q).1.trans (pow_le_pow_right₀ (one_le_two (α := ℝ)) hq)
        have h₂ : h ≤ 1/c₀ * 2^lam := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀]
          linarith only [h₁, mul_comm c₀ h]
        have h₃ : 0 ≤ 2540*K * (2:ℝ)^lam := by positivity
        linarith only [h₂, h₃]
      simp only [z₀, hlam, ↓reduceIte, tsum_zero, le_refl]
  exact (s₁.trans (tsum_le_tsum s₂)).trans
    (tsum_comm.le.trans (tsum_le_tsum s₃))

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
