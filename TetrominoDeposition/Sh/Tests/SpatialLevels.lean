/-
Le Chen. Compare successive ages up to the actual horizon and test both signs at the
first scale, Chapter 20. Adapted from Cell/CoverTests.
-/
module

public import TetrominoDeposition.Sh.Tests.SpatialChain
public import TetrominoDeposition.Sh.Tests.LocalGroup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

def ComparisonWith (A C c : ℝ) : Prop :=
  ∀ (t l₁ l₂ : Time), let S := min l₁ l₂; let T := max l₁ l₂
  1 ≤ S → (T : ℝ) ≤ A*S → T ≤ t → ∀ (i : ℤ) (w β z : ℝ), -(1/2) ≤ w → w < β → β < z → z ≤ 1/2 →
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
    ∃ F : Set ClockField, IsLocal (box t T i (C * T)) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let v := anchorSpeed P N
        Δ ≤ min (β - w) (z - β) * (secant v β z - secant v w β) →
          (∀ᵐ ω ∂P, bond (N ω) t l₂ z i < bond (N ω) t l₁ w i →
            fieldOf (N ω) full ∈ F) ∧
          P.real {ω | fieldOf (N ω) full ∈ F} ≤
            C * (1+(S:ℝ))^C * Real.exp (-(c * S * Δ^2))

variable {A : ℝ} {C₀ c₀ : ℝ} {V : ℝ → ℝ}

/-- The comparison between the ages min(s,S₁) and min(s,S₂), with either one
at the lower slope. When s ≤ S₁ the ages agree and the test is empty. -/
lemma level_test (H : ComparisonWith.{u} A C₀ c₀) (hC₀ : 0 < C₀)
    (hV : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = V)
    {s S₁ S₂ : Time} (h12 : S₁ ≤ S₂) (hS : 1 ≤ S₁) (hr : (S₂:ℝ) ≤ A*S₁) {l₁ l₂ : Time}
    (hl : (l₁ = min s S₁ ∧ l₂ = min s S₂) ∨ (l₁ = min s S₂ ∧ l₂ = min s S₁)) (i : ℤ)
    {w β z Δ : ℝ} (h₁ : -(1/2) ≤ w) (h₂ : w < β) (h₃ : β < z) (h₄ : z ≤ 1/2)
    (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1)
    (hgap : Δ ≤ min (β - w) (z - β) * (secant V β z - secant V w β)) :
    ∃ F : Set ClockField, IsLocal (box s (min s S₂) i (C₀ * (min s S₂ : Time))) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, bond (N ω) s l₂ z i < bond (N ω) s l₁ w i →
          fieldOf (N ω) full ∈ F) ∧
        P.real {ω | fieldOf (N ω) full ∈ F} ≤
          C₀ * (1+(S₁:ℝ))^C₀ * Real.exp (-(c₀ * S₁ * Δ^2)) := by
  by_cases hs : S₁ < s
  · have e₁ : min s S₁ = S₁ := min_eq_right hs.le
    have hm : S₁ ≤ min s S₂ := le_min hs.le h12
    have emin : min l₁ l₂ = S₁ := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [e₁, min_eq_left hm]
      · rw [e₁, min_eq_right hm]
    have emax : max l₁ l₂ = min s S₂ := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [e₁, max_eq_right hm]
      · rw [e₁, max_eq_left hm]
    have h := H s l₁ l₂
    simp only [emin, emax] at h
    obtain ⟨F,hF,hP⟩ := h hS ((NNReal.coe_le_coe.mpr (min_le_right s S₂)).trans hr) (min_le_left _ _) i w β z h₁ h₂ h₃ h₄ Δ hΔ hΔ₁
    refine ⟨F,hF,fun Ω _ P _ N hc => ?_⟩
    have g := hP Ω P N hc
    rw [hV Ω P N hc] at g
    exact g hgap
  · rw [not_lt] at hs
    have e₁ : min s S₁ = s := min_eq_left hs
    have e₂ : min s S₂ = s := min_eq_left (hs.trans h12)
    have el : l₁ = s ∧ l₂ = s := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by simp [e₁, e₂],by simp [e₁, e₂]⟩
    refine ⟨∅,isLocal_empty _,fun Ω _ P _ N hc => ⟨?_,?_⟩⟩
    · filter_upwards [(depth_and_good hc).2] with ω hn hlt
      rw [el.1, el.2] at hlt
      exact absurd hlt (not_lt.2 (bond_mono hn _ _ _ (h₂.trans h₃).le))
    · have e : {ω | fieldOf (N ω) full ∈ (∅ : Set ClockField)} = ∅ := rfl
      rw [e, measureReal_empty]
      positivity

lemma first_test {K d : ℝ} (H : Bounds.{u} V K d) (hK : 1 ≤ K)
    (s L : Time) (hL : L ≤ s) (i : ℤ) (n : ℕ) {σ b Y : ℝ} (hσ : |σ| ≤ 1/2)
    (hb : 0 < b) (hb1 : b ≤ 1) (hY : 1 ≤ Y) (hLY : (L:ℝ) ≤ Y) :
    ∃ F : Set ClockField, IsLocal (box s L i (n + 4*(⌈73*Y⌉₊ : ℝ))) F ∧
      (∀ n' : Counts, good n' → fieldOf n' full ∉ F →
        ∀ τ ∈ ({σ,-σ} : Finset ℝ), ∀ z ∈ ({i,i+n} : Finset ℤ),
        |straight n' (s-L) s τ z - (L:ℝ)*V τ| ≤ b*Y/4) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P.real {ω | fieldOf (N ω) full ∈ F} ≤
            4*K*(1+Y)*Real.exp (-(d/16*b^2*Y)) := by
  let J := ({i,i+n} : Finset ℤ)
  let U := ({σ,-σ} : Finset ℝ)
  let k := ⌈73*Y⌉₊
  let D := box s L i (n + 4*(k:ℝ))
  have ha : ∀ τ ∈ U, |τ| ≤ 1/2 := by
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl|he
    · exact hσ
    rw [Finset.mem_singleton.mp he,abs_neg]
    exact hσ
  have hw := tsub_tsub_cancel_of_le hL
  have hD : ∀ j ∈ J, ∀ p : Tag, p.1 ∈ Finset.Icc (j-4*k) (j+4*k) → Ioc (s-L) s ⊆ D p := by
    intro j hj p hp v hv
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at hj
    rw [Finset.mem_Icc] at hp
    have e : |p.1 - i| ≤ (n:ℤ) + 4 * (k:ℤ) := by rw [abs_le]; omega
    exact ⟨by exact_mod_cast e,hv⟩
  obtain ⟨F,hF,hf,hp⟩ := group_test H hY (show 0 < b/4 by positivity) (by linarith)
    (tsub_le_self : s-L ≤ s) (by rw [hw]; exact hLY) J U ha k (Nat.le_ceil _) hD
  refine ⟨F,hF,?_,?_⟩
  · intro n' hn hf' τ hτ z hz
    have hh := (hf n' hn hf' z hz τ hτ).2
    rw [hw] at hh
    exact hh.trans_eq (by ring)
  intro Ω _ P _ N hn
  have hj : (J.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hu : (U.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  refine (hp Ω P N hn).trans ?_
  calc
    _ ≤ 2*2*(K*(1+Y)*Real.exp (-(d*(b/4)^2*Y))) := by gcongr
    _ = _ := by rw [show d*(b/4)^2*Y = d/16*b^2*Y by ring]; ring

end TetrominoDeposition.Sh.AnchorTest
