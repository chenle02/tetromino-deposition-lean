/-
Le Chen. A uniform offer comparison at the middle time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersRestriction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

lemma twice_power {u v : ℝ} (h : u < v) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ u ≤ (n : ℝ) ^ v := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 2)] with n hn hp
  calc
    _ ≤ (n : ℝ) ^ (v - u) * (n : ℝ) ^ u := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

lemma windows (b : ℕ → ℝ) {d₀ d : ℝ} (hd : d₀ < d) :
    ∀ᶠ n : ℕ in atTop, window b d₀ n ≤ window b d n ∧ cut b d₀ n ≤ window b d n := by
  filter_upwards [twice_power hd] with n hn
  have h : (n : ℝ) ^ d₀ ≤ (n : ℝ) ^ d :=
    le_trans (le_mul_of_one_le_left (by positivity) one_le_two) hn
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
    Nat.floor_mono (mul_le_mul_of_nonneg_right hn (sq_nonneg _))⟩

/-- Conditional on the rows, both the unpinned maximum and the subtracted
height are spatial offers on the initial window. -/
lemma localized_gap {σ ν : Gaussian.Law} {C : ℝ} {U I : Finset ℤ} {m k : ℕ}
    (h : AtWindow U σ ν C) (hk : Gaussian.radius k ⊆ U)
    (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m) (f : ℤ → ℝ)
    {a : Rows} (ha : ∀ j ∈ Gaussian.radius m, (sites k (a j)).Nonempty) :
    Gap σ ν (C + C) (fun X => localized k I hI f (a, X)) := by
  have hmax := finite_sup hI (fun j X => best k (a j) X + f j)
    (p := IsOffer U) (fun _ hx _ hy => hx.sup hy)
    (fun j hj => (best_isOffer (ha j (hm hj)) hk).add_const (f j))
  exact (h.apply hmax).sub (h.apply (best_isOffer (ha 0 (zero_in _)) hk))

end Offers

open Offers

/-- E:tt-middle. Each of the two restriction errors is counted once.
The initial comparison is used twice before averaging and once afterwards. -/
theorem middleOffers : MiddleOffers := by
  intro b d d₀ e D _ _ hd _ _ σ ν _ _ μ _ ρ _ _ hσ hμ hcomp hfirst hwalk
  obtain ⟨A, hA, ha⟩ := hfirst
  obtain ⟨B, hB, hb⟩ := hwalk
  obtain ⟨C, hC, hc⟩ := hcomp
  refine ⟨A + B + 3 * C, by positivity, ?_⟩
  filter_upwards [hμ, ha, hb, hc, windows b hd] with n hp hs ht hu hw
  obtain ⟨hrow, his, γ, _, hγ₁, hγ₂, hγ, hcost⟩ := hs
  obtain ⟨_, hit, γ', _, hγ₁', hγ₂', hγ', hcost'⟩ := ht
  have h : AtWindow (Gaussian.radius (window b d n)) σ ν (C * b n * (n : ℝ) ^ (-e)) := hu
  intro I hI hsub f
  have ix := localized_integrable hI hsub f his
  have iy := localized_integrable hI hsub f hit
  obtain ⟨_, h₁⟩ := transfer hI hsub f hσ ix hγ₁ hγ₂ hγ
  obtain ⟨hi, h₂⟩ := transfer hI hsub f hp iy hγ₁' hγ₂' hγ'
  have h₃ := average ix iy (hrow.mono fun _ hr =>
    (localized_gap h (radius_mono hw.2) hI hsub f hr).2.2)
  obtain ⟨_, hj, h₄⟩ := h I hI (hsub.trans (radius_mono hw.1)) f
  refine ⟨hi, hj, ?_⟩
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hcost, hcost']

end TetrominoDeposition.Endgame
