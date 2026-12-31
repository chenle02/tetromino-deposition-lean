/-
Le Chen. Gated failures and the successful event cover. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateChangeGate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateGate

/-- only retains dyadic radii whose allowance reaches h. -/
lemma allowance {h c₀ D : ℝ} (hc : 0 < c₀) (hd : 1/c₀ ≤ D) {l : ℕ}
    (hl : c₀*h ≤ (2:ℝ)^l) : h ≤ D * 2^l := by
  calc
    h = (1/c₀) * (c₀*h) := by field_simp
    _ ≤ (1/c₀) * 2^l := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t s : Time}

def far (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ) (d : ℕ) : Set Ω :=
  {w | (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a|}

lemma far_null (hm : MarkedClocks α μ N M) (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) (d : ℕ) : NullMeasurableSet (far N M t s y a i d) μ := by
  have hg : MeasurableSet (gate N M s (farGate t s y a i d)) :=
    clocks_meas hm (restart_meas _ (far_meas t s y a i d))
  exact hg.nullMeasurableSet.congr (far_eq hm hst hy a i d)

/-- Replace the reader by the actual cut at every allowance, including
the enlarged allowance on the right. -/
lemma transfer (hm : MarkedClocks α μ N M) (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) (d : ℕ) (H : Set Ω) {h ω c₀ D c A' A : ℝ}
    (hc : 0 < c₀) (hd : 1/c₀ ≤ D) (ha : A' ≤ A)
    (hr : let E := gate N M s (farGate t s y a i d)
          μ (E ∩ counted N M t s y a i h ∩ H) ≤
            ENNReal.ofReal A' * ∑' l : ℕ, (if c₀*h ≤ (2:ℝ)^l then
              ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ)*(1-ω)))) *
                μ (E ∩ counted N M t s y a i (D*2^l)) else 0)) :
    let E := far N M t s y a i d
    μ (E ∩ counted N M t s y a i h ∩ H) ≤
      ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
        ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ)*(1-ω)))) *
          μ (E ∩ counted N M t s y a i (D*2^l)) else 0) := by
  have he : ∀ x, gate N M s (farGate t s y a i d) ∩ counted N M t s y a i x =ᵐ[μ]
      far N M t s y a i d ∩ counted N M t s y a i x :=
    fun _ => (far_eq hm hst hy a i d).inter .rfl
  dsimp only at hr ⊢
  rw [← measure_congr ((he h).inter (show H =ᵐ[μ] H from .rfl))]
  refine hr.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _).trans ?_)
  refine mul_le_mul_right (tsum_le_tsum fun l => ?_) _
  by_cases hl : c₀*h ≤ (2:ℝ)^l
  · rw [ite_eq_left hl, ite_eq_left (allowance hc hd hl), measure_congr (he _)]
  · rw [ite_eq_right hl]
    exact bot_le

end LateGate

open LateGate

/-- Combine the passing changes with the counted redraw at each
fixed launch time, price and site. No choices need to be made in s. -/
theorem lateChangeSupply : LateChangeSupply.{u} := by
  intro α _ redraw change
  obtain ⟨η, he, he1, chooseP⟩ := change
  refine ⟨η, he, he1, fun ω hw hw' => ?_⟩
  obtain ⟨P₀, hp, chooseTests⟩ := chooseP ω hw hw'
  refine ⟨P₀, hp, fun P hP => ?_⟩
  obtain ⟨c₀, K, c, A₀, hc₀, hk, hc, ha₀, step⟩ := chooseTests P hP
  obtain ⟨A', D, c', _, hd, hD, hc', bound⟩ :=
    redraw ω hw (by linarith) c₀ K c hc₀ hk hc
  let A := max A₀ A'
  obtain ⟨B, H, hb, hh, supply⟩ := step A (le_max_left _ _)
  refine ⟨A, B, D, c', H, ha₀.trans (le_max_left _ _), hb, hd, hc', hh,
    fun Ω _ μ _ N M hm t ht n hn h hH s hs hst a => ?_⟩
  have h1 := hh.trans hH
  have hs0 : 0 < s := by
    exact_mod_cast (lt_trans (by positivity : 0 < 3*h^P) hs)
  have hy : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  obtain ⟨W, hw₁, hw₂, per⟩ := supply Ω μ N M hm t ht n hn h hH s hs hst a
  refine ⟨W, hw₁, hw₂, fun i => ?_⟩
  obtain ⟨lev, u, z, G, F, S, hl, hS, cover, pay⟩ := per i
  let d := FixedCount.budget A h
  let L := far N M t s n a i d ∩ counted N M t s n a i h
  let R := {w | fieldOf (N w) (M w) ∈ failed s G F}
  have hr : MeasurableSet R := clocks_meas hm (failure_meas hl)
  have hL : NullMeasurableSet L μ :=
    (far_null hm hst hy a i d).inter (counted_null hm hst hy a i h)
  refine ⟨S, L ∩ R, hS, hL.inter hr.nullMeasurableSet, ?_, pay, ?_⟩
  · have hpass : L ∩ Rᶜ =ᵐ[μ] ⋃ q, S q := cover
    change L =ᵐ[μ] (⋃ q, S q) ∪ (L ∩ R)
    filter_upwards [hpass] with w hw
    rw [mem_union, ← hw]
    simp only [mem_inter_iff, mem_compl_iff]
    tauto
  · exact transfer hm hst hy a i d R hc₀ hD (show A' ≤ A from le_max_right _ _)
      (bound Ω μ N M hm t s hs0 hst n hn a i h h1 lev u z G F hl _ (far_meas t s n a i d))

end TetrominoDeposition.Cell
