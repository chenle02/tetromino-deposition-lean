/-
Le Chen. T:sh-order, I10f. Choice of the multiplier and duration threshold. Book,
Chapters 16 and 20. Based on Shells.Repeat.Closure, with bar rewards in book units.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofScale
public import TetrominoDeposition.Sh.UprightRepeatProofInput

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales Shape)

open Shells.Repeat (height_atTop small width_small)
open Topology

universe u

theorem repeated (paths : UprightPaths.{u}) (S : Scales) (w : ℝ → ℝ)
    (h : Dual.Standing S w) (hv : 0 ≤ w 0) (hcosts : SlabCosts.{u} S w) :
    RepeatedBarriers.{u} S (w 0) := by
  intro k hk
  have hS := h.physical
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  -- the constants that depend on k only
  obtain ⟨ε, hε0, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*k = 1/1000 :=
    ⟨1/(1000*k), by positivity, by field_simp⟩
  have hε4 : ε < 1/4 := by nlinarith
  obtain ⟨q₁,l₁,C,k',hcone,hC,-,costs⟩ := hcosts ε ⟨hε0,hε4⟩
  obtain ⟨B₀,-,small_shape⟩ := Ordinary.smaller h
  obtain ⟨F,valid,hq₁,hl₁⟩ := small_shape q₁ l₁ hcone
  obtain ⟨q, β, A₀, hq, hqF, hβ, hA₀, hβA, hspeed, out⟩ := Shells.Repeat.choice valid hS
  have hp := Shells.Repeat.price_of valid out
  have hP : Price F.Φ F.C q β := ⟨hp.nonneg,hp.zero,hp.lip,hp.out⟩
  have hA0 : 0 < A₀ := zero_lt_one.trans_le hA₀
  have hFC : 0 ≤ F.C := zero_le_one.trans valid.C_ge
  refine ⟨max 1 ((2*w 0*A₀+5)*k), le_max_left _ _, fun η D R ε₀ hη _ _ hε₀ => ?_⟩
  let D' := max 1 R
  have hDp : 0 < D' := zero_lt_one.trans_le (le_max_left _ _)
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
  refine ⟨max S.t₀ s₁, le_max_left _ _, ?_⟩
  intro s hs e a b hab z A B' J hAn _ _ _ _ hAJ _ hJr Ω _ P _ N hn
  have hg := (paths.search.2 Ω P N hn).1.mono fun _ hw => hw.1
  have hcl := marked hn
  obtain ⟨hs8, ⟨n1, n2, n3, n4⟩, ⟨-, -, -, n5⟩, n6, n7, n8⟩ := hs₁ s ((le_max_right _ _).trans hs)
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
  have hJw : J ⊆ siteWindow z (D'*S.W s) :=
    fun i hi => (show |(i:ℝ)-z| ≤ R * S.W s from hJr hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Shells.Repeat.width_pos hS hs0).le)
  have herror := slab_error paths.geometry h hcone valid hq₁ hl₁ (by linarith : ε ≤ 1)
    (costs e s ⌊z⌋ u (by linarith) hu) hn hg
  have key := at_scale (B' := B') hcl hS valid hP hv hC hu hk1 hε0 hε4 hεk hq hqF hβ hA₀ hβA hspeed
    hρ0 hMc hs8 hh0 (mul_pos hd hBs) (mul_pos hρ0 hBs).le
    (n1.trans (mul_le_mul_of_nonneg_right r2 hBs.le)) n2 n3 n4 m1
    (by linarith [mul_le_mul_of_nonneg_right r1 hBs.le]) m4
    (by linarith [mul_le_mul_of_nonneg_right hd1 hBs.le])
    (by linarith [mul_le_mul_of_nonneg_right hd2 hBs.le]) m7 hAn hAJ
    (fun i hi => (hJw hi).trans m8) (herror.trans hCε)
  refine ⟨bad_meas hn hab hs0 hg,bad_meas hn hab hs0 hg,?_⟩
  rw [bad_prob hn hab hs0,bad_prob hn hab hs0]
  refine le_trans (real_mono (ae_of_all _ fun ω hω hj => hω ((joined_univ _ _ _ _ _ _ _).mpr ?_))) key
  obtain ⟨p, h1, h2, h3, h4⟩ := hj
  refine ⟨p, h1, h2, h3, peak_mono h4 ?_⟩
  have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 ((2*w 0*A₀+5)*k)) hh0.le
  have h6 : η*S.B s ≤ k*(η*S.B s) := le_mul_of_one_le_left hh0.le hk1
  refine le_trans (le_of_eq_of_le ?_ (add_le_add_right h6
    (w 0*(2*A₀*k*(η*S.B s))+4*k*(η*S.B s)))) (le_of_eq_of_le ?_ h5) <;> ring

end TetrominoDeposition.Sh.Upright.Repetition
