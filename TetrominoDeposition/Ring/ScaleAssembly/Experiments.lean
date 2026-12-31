/-
Le Chen. The common rate, the stationary law and the caller tables. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleAssembly.Factors
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ScaleAssembly

open Graphical Crossover

/-- Choose the tolerance and comparison factors before the width. Use
the test experiment for the rate bounds and the same σ₂ on every stream. -/
lemma observations.{u} (common : CommonLimits.{u}) (rates : MatchingRates.{u})
    {α : unitInterval} {B : ℝ → ℝ} {t₀ kv Kv : ℝ}
    (ha : 0 < (α : ℝ)) (ht : 1 ≤ t₀) (hv : 0 < kv) (hV : kv ≤ Kv)
    (hp : poisson.{u} α B) (hf : fixed.{u} α B) :
    ∃ (L₁ : ℕ) (s ε k K : ℝ), 6 ≤ L₁ ∧ t₀ ≤ s ∧ 0 < ε ∧ 0 < k ∧ k ≤ K ∧
      (k ≤ kv ∧ Kv ≤ K) ∧
      ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ S T : ℝ, s ≤ S → S ≤ T →
        (B T)^2 = (L:ℝ) → Real.sqrt T / L ≤ ε →
        let μ := Cell.cellLaw α
        let l := (L : ℝ)
        let γ := launchSpeed L μ
        ∃ σ₂ : ℝ,
          (∃ π : Measure (Surface L), Stationary μ π ∧ TimeStationary μ π ∧
            Integrable widthSq π ∧ bounds k K (saturated π) l) ∧
          bounds k K (l * (σ₂ + γ^2)) (l / T) ∧ bounds k K σ₂ (1 / T) ∧
          ScaleExperiments.{u} L α B T S k K σ₂ := by
  obtain ⟨Lp, sp, cp, Cp, hcp, hCp, pois⟩ := hp
  obtain ⟨Lf, sf, cf, Cf, hcf, _, count⟩ := hf
  obtain ⟨ε, cr, Cr, he, hcr, _, rate⟩ := rates α ha B cp Cp hcp hCp
  obtain ⟨k, K, hk, hK, wv, wp, wf, wr⟩ :=
    factors (Y := Cp) (Z := Cf) (A := Cr) hv hV hcp hcf hcr
  refine ⟨max 6 (max Lp Lf), max t₀ (max sp sf), ε, k, K, le_max_left _ _,
    le_max_left _ _, he, hk, hK, wv, ?_⟩
  intro L _ hL S T hs hT hm hsmall μ l γ
  obtain ⟨h6, hL'⟩ := max_le_iff.mp hL
  obtain ⟨hlp, hlf⟩ := max_le_iff.mp hL'
  obtain ⟨ht₀, hs'⟩ := max_le_iff.mp hs
  obtain ⟨hsp, hsf⟩ := max_le_iff.mp hs'
  have h1 := ht.trans (ht₀.trans hT)
  have ht' := zero_lt_one.trans_le h1
  obtain ⟨⟨π, hπ, hπ', hi, hw⟩, tab⟩ := pois L hlp T (hsp.trans hT) hm
  have fix := count L hlf T (hsf.trans hT) hm
  obtain ⟨σ₂, _, ⟨W, m, Q, hQ, Z, J, hz, hj⟩, caller⟩ := common α ha L (by omega)
  have r := rate L h6 T σ₂ h1 hm hsmall W Q Z hz J hj
    (((caller W Q Z hz).2.2 J hj).2) (fun t h =>
      tab W Q Z hz t (J t) (hj t).1 (hj t).2.1 (hj t).2.2 ((hsp.trans hT).trans h))
  have hl : 0 < l := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨σ₂, ⟨π, hπ, hπ', hi, widen wp hl.le hw⟩, widen wr (by positivity) r.1,
    widen wr (by positivity) r.2, ?_⟩
  intro Ω _ P _ Y hy
  obtain ⟨_, lim, time⟩ := caller Ω P Y hy
  refine ⟨fun n h => widen_table wf (by positivity) ht'.le (fix Ω P Y hy n (hsf.trans h)),
    lim, ?_⟩
  intro N hn
  exact ⟨fun t h => widen_table wp t.2 ht'.le
    (tab Ω P Y hy t (N t) (hn t).1 (hn t).2.1 (hn t).2.2 (hsp.trans h)), (time N hn).2⟩

end TetrominoDeposition.Ring.ScaleAssembly
