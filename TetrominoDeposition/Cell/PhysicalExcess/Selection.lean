/-
Le Chen. Finite two-age selection on a single marked space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Moment
public import TetrominoDeposition.Cell.PhysicalExcess.GridProof
public import TetrominoDeposition.Cell.PhysicalExcess.Pair
public import TetrominoDeposition.Cell.PhysicalExcess.Parameters

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Shells.Variables

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {v B : ℝ → ℝ}
  {L D e ε ρ : ℝ}

/-- First fix the grid tolerance, then the moment constant, and only then
the joining multiplier and the number of steps. A single physical tilt
is used at every point of both grids. -/
lemma on_model (hm : MarkedClocks α P N M) (hmod : PhysicalModulus.{u})
    (ha : 0 < (α:ℝ)) (hB : PhysicalScaleProps v B) (hf : FixedTailBounds.{u} α v B)
    (hshort : ScaleShortfallInput.{u} α v B) (hsp : FlatSpatialMoments.{u} α)
    (hno : ¬ ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s))
    (d₀ : ℕ) (T : ℝ) (hl : 0 < L) (hd : 0 < D) (he : 0 < e)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ t u : Time, max 1 T ≤ (u:ℝ) ∧ (t:ℝ) = 4^d₀ * (u:ℝ) ∧
      1 / 4^d₀ ≤ (B u)^2 / (B t)^2 ∧ (B u)^2 / (B t)^2 ≤ (1+ρ)/4^d₀ ∧
      ∀ l : Time, l = t ∨ l = u → ∀ z : ℝ,
        P.real (physicalExcessSet N M (v 0) (B l) 0 l z L D e) ≤ ε := by
  obtain ⟨_,_,_,_,_,hall⟩ := hf.1
  have hv := (hall Ω P N M hm).1
  obtain ⟨p,δ,b₀,hp,hδ,_,hg⟩ := grid_estimate hm hsp hl hd he hε
  obtain ⟨c,T₀,hc,hT₀,hbins⟩ := tilted_moment hm ha hB hf hshort hmod
  obtain ⟨n,hn,hcn⟩ := anchor_index hc
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  obtain ⟨C,hC,hsecond⟩ := hbins (1/(2*(n:ℝ))) (by positivity)
  obtain ⟨m,K,η,hM,hη,hηρ,hη₁,herr,hK⟩ := error_budget (C := C) hδ hρ hρ'
  obtain ⟨A,hnA,hA⟩ := start_index p n
  let R : ℕ := 4^d₀
  let J := R*(m^K*A)
  have hr : 1 ≤ R := one_le_pow₀ (by decide : 1 ≤ (4:ℕ))
  have hnJ : n ≤ J := hnA.trans ((le_mul_of_one_le_left (Nat.zero_le A)
    (one_le_pow₀ hM : 1 ≤ m^K)).trans (le_mul_of_one_le_left (Nat.zero_le _) hr))
  obtain ⟨Tb,htb⟩ := eventually_atTop.mp (hB.2.2.2.1.eventually_ge_atTop b₀)
  obtain ⟨s,hs,hflat⟩ := little_change hB hno hη J
    (show 1 ≤ max (max 1 T) (max T₀ Tb) from le_max_of_le_left (le_max_left _ _))
  obtain ⟨hsT,hs'⟩ := max_le_iff.mp hs
  obtain ⟨hs₀,hsb⟩ := max_le_iff.mp hs'
  have hs₁ := hT₀.trans hs₀
  have hspos := zero_lt_one.trans_le hs₁
  let r := age s n
  let h := 1 / B r
  have hh : 0 < h := one_div_pos.mpr (hB.1 _ (hspos.trans_le (age_ge s hn)))
  have hsmall := anchor_small hB hspos hn hc hcn hnJ hflat hη₁
  let ok (l : Time) := ∀ z : ℝ,
    P.real (physicalExcessSet N M (v 0) (B l) 0 l z L D e) ≤ ε
  have hready (j : ℕ) (hj : A ≤ j) (hj' : j ≤ J) :
      Ready P N M v B h C η (age s j) ∧
      ((∫ ω, max (tilted N M (v 0) h (B (age s j)) (age s j) 0 ω - 1) 0 ∂P) ≤ δ →
        ok (age s j)) := by
    have hj₁ := hn.trans (hnA.trans hj)
    have hst := age_ge s hj₁
    have ht := hspos.trans_le hst
    have hrt : 2*p^2*(r:ℝ) ≤ age s j := by
      rw [age_coe s j, age_coe s n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA.trans (by exact_mod_cast hj)) hspos.le
    have hut := age_mono s hj'
    rw [age_coe s J] at hut
    obtain ⟨hk,hp',hjB,hlow,hup⟩ := slope_bounds hB hspos hn' (age_coe s n) hp
      (age_coe s j) hrt (hflat _ _ le_rfl hst hut) hη₁
    obtain ⟨hi,h₂⟩ := hsecond s _ j h hs₀ hj₁ (age_coe s j) hh (hp.trans hp') hsmall hjB
    have hpos := mul_pos hh (pow_pos (hB.1 _ ht) 2)
    obtain ⟨hm₂,hsq,hlo⟩ := scaled_moment hm hpos hlow hC hi h₂
    exact ⟨⟨ht,hk,hpos,hlow,hup,hm₂,hsq,hlo,scaled_mean hm hv ht hk⟩,
      hg _ _ _ _ (hs₁.trans hst) (htb _ (hsb.trans hst)) hh hp'⟩
  obtain ⟨t,u,hu,hrel,hw,hw',hot,hou⟩ := select_pair hm hB hC hη hη₁ hM hr
    (hn.trans hnA) hs₁ hflat herr hK ok hready
  have hR : (R:ℝ) = 4^d₀ := by simp [R]
  rw [hR] at hrel hw hw'
  refine ⟨t,u,hsT.trans hu,hrel,hw,hw'.trans
    (div_le_div_of_nonneg_right (add_le_add_right hηρ 1) (by positivity)),?_⟩
  rintro l (rfl|rfl)
  · exact hot
  · exact hou

end TetrominoDeposition.Cell.PhysicalExcess
