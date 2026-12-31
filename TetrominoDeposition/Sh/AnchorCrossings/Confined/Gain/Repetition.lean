/- Le Chen. D1–D3, IV.1. Repeat the square connection test on the original clocks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.RepeatClosure
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical (Counts Clocks)
open Shells Gain

universe u

open Topology
open Gain.Repetition
open Repeat (choice price_of height_atTop small width_small real_mono)

/-- Square repetition from the simultaneous square cost comparison. -/
theorem repeatFromCosts : RepeatFromCosts.{u} := by
  intro hslab w S hg hS Ω _ P _ N hn f k hk
  have hcl : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have hcosts := square_costs hslab hg hS hn hcl
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv : 0 ≤ w 0 := (Slab.III2.speed hg).2.2.1
  -- the constants that depend on k only
  obtain ⟨ε, hε0, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*k = 1/1000 :=
    ⟨1/(1000*k), by positivity, by field_simp⟩
  have hε4 : ε < 1/4 := by nlinarith
  obtain ⟨B₀, -, hc⟩ := hcosts
  obtain ⟨F, C, k', valid, hC, -, cost⟩ := hc ε ⟨hε0, hε4⟩
  obtain ⟨q, β, A₀, hq, hqF, hβ, hA₀, hβA, hspeed, out⟩ := choice valid hS
  have hP := price_of valid out
  have hA0 : 0 < A₀ := zero_lt_one.trans_le hA₀
  have hFC : 0 ≤ F.C := zero_le_one.trans valid.C_ge
  refine ⟨max 1 ((2*w 0*A₀+5)*k), le_max_left _ _, fun η D D' ε₀ hη hD hDD hε₀ => ?_⟩
  have hDp : 0 < D' := hD.trans_le hDD
  obtain ⟨u, hu, hCε⟩ : ∃ u : ℝ, 1 ≤ u ∧ C*Real.exp (-u) ≤ ε₀ := by
    refine ⟨max 1 (Real.log (C/ε₀)), le_max_left _ _, ?_⟩
    have h1 : C/ε₀ ≤ Real.exp (max 1 (Real.log (C/ε₀))) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact le_max_right _ _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ hε₀).1 h1
  obtain ⟨d₀, hd, hd1, hd2⟩ : ∃ d₀ : ℝ, 0 < d₀ ∧ (β*q+w 0)*d₀ ≤ η/4 ∧ d₀ ≤ η/4 := by
    have h0 : 0 ≤ β*q+w 0 := by positivity
    refine ⟨η/(4*(β*q+w 0+1)), by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hη.le h0]
  obtain ⟨ρ, hρ0, r1, r2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η/100 ∧ ρ ≤ d₀ :=
    ⟨min (η/100) d₀, lt_min (by positivity) hd, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = 1 + q + (w 0+ρ)/(3*β) := ⟨_, rfl⟩
  have hMc0 : 0 ≤ Mc := by rw [hMc]; positivity
  have hB := height_atTop hS
  have hFq : 0 < F.q - q := by linarith
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((eventually_ge_atTop (8:ℝ)).and
    ((small hS (u := u) (M := Mc) (C := C) (G := F.C+w 0) (l := 2*A₀*k*η) (ρ := ρ)
        hu hMc0 (by linarith) (by positivity) hρ0 k').and
    ((small hS (u := u) (M := Mc) (C := C) (G := F.C+w 0) (l := 24*k*η/β) (ρ := ρ)
        hu hMc0 (by linarith) (by positivity) hρ0 k').and
    (((width_small hS).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*D')))).and
    ((hB.eventually_ge_atTop ((2*F.C+β+w 0)*20/η)).and
      (hB.eventually_ge_atTop (1/((F.q-q)*d₀))))))))
  refine ⟨max S.t₀ s₁, le_max_left _ _, fun s hs a z A B' J hAn hBn _ _ _ hAJ _ hJw => ?_⟩
  obtain ⟨hs8, ⟨n1, n2, n3, n4⟩, ⟨-, -, -, n5⟩, n6, n7, n8⟩ := hs₁ s ((le_max_right _ _).trans hs)
  have ht : S.t₀ ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hBs : 0 < S.B s := hS.pos s hs0
  have hh0 : 0 < η*S.B s := mul_pos hη hBs
  have hL : 2*A₀*k*η*S.B s = 2*A₀*k*(η*S.B s) := by ring
  rw [hL] at n2 n4
  have m1 : (2*F.C+β+w 0)*20 ≤ η*S.B s := by
    rw [div_le_iff₀ hη] at n7; linarith
  have m4 : 1 ≤ (F.q-q)*(d₀*S.B s) := by
    rw [div_le_iff₀ (mul_pos hFq hd)] at n8; linarith
  have m7 : 6*k*(η*S.B s)/β ≤ s/4 := by
    have e : 24*k*η/β*S.B s = 4*(6*k*(η*S.B s)/β) := by ring
    rw [e] at n5; linarith
  have m8 : D'*S.W s ≤ s/4 := by
    rw [div_lt_div_iff₀ hs0 (by positivity)] at n6; linarith
  have key := at_scale (B' := B') hcl hS valid hP hv hC hu hk1 hε0 hε4 hεk hq hqF hβ hA₀ hβA hspeed
    hρ0 hMc hs8 hh0 (mul_pos hd hBs) (mul_pos hρ0 hBs).le
    (n1.trans (mul_le_mul_of_nonneg_right r2 hBs.le)) n2 n3 n4 m1
    (by linarith [mul_le_mul_of_nonneg_right r1 hBs.le]) m4
    (by linarith [mul_le_mul_of_nonneg_right hd1 hBs.le])
    (by linarith [mul_le_mul_of_nonneg_right hd2 hBs.le]) m7 hAn hAJ
    (fun i hi => (hJw hi).trans m8) ((cost s ht a ⌊z⌋ u hu).trans hCε)
  refine le_trans (real_mono (ae_of_all _ fun ω hω hj => hω ?_)) key
  obtain ⟨p, h1, h2, h3, hjp, h4⟩ := hj
  refine ⟨p, h1, h2, h3, hjp, peak_mono h4 ?_⟩
  have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 ((2*w 0*A₀+5)*k)) hh0.le
  have h6 : η*S.B s ≤ k*(η*S.B s) := le_mul_of_one_le_left hh0.le hk1
  refine le_trans (le_of_eq_of_le ?_ (add_le_add_right h6
    (w 0*(2*A₀*k*(η*S.B s))+4*k*(η*S.B s)))) (le_of_eq_of_le ?_ h5) <;> ring

end TetrominoDeposition.Sh.Crossing.Confined
