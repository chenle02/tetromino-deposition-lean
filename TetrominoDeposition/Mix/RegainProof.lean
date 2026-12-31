/-
Le Chen. L:mix-n-55, the return with a gain, closed. If no connection gains, the flat return
is made of cheap pieces with probability at least 3/4, but a return with many cheap pieces has
probability at most 1/e. So some connection gains, and its repetition gives the return. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RegainLikely
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells Shells.GainLaw Shells.GainBins
open Repeated Regain

universe v

/-- **L:mix-n-55.** -/
theorem returnGainSupply : ReturnGainSupply.{v} := by
  intro hscale hratio _ hloss hmot hjoin hrep H hH
  obtain ⟨p₀, s₁, hp₀, hs₁, hrare⟩ := rare hmot
  obtain ⟨η, s₂, hη, hη1, hs₂, hun⟩ := unlikely hmot hloss hrep hp₀
  obtain ⟨N, ζ, κ, T₁, hN, hζ, hκ, hT₁, hlike⟩ := likely hscale hratio hmot hjoin hη hη1
  obtain ⟨m, p, T₂, hm, hp, hT₂, hret⟩ := returns hscale hratio hjoin hH hκ hζ
  obtain ⟨_, _, s₃, -, -, hs₃, hscale⟩ := hscale
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm0 : 0 < m := by linarith
  let s₀ := max (max s₁ s₂) s₃
  have hs₀ : 1 ≤ s₀ := hs₃.trans (le_max_right _ _)
  let T₀ := max (max T₁ T₂) (2 * N * s₀)
  have h0 : 1 ≤ T₀ := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨p, m * T₀, hp, one_le_mul_of_one_le_of_one_le hm h0, ?_⟩
  intro S _ X t A ht hA e y he
  let T := t / m
  have hmT : m * T = t := mul_div_cancel₀ t hm0.ne'
  have hT : T₀ ≤ T := (le_div_iff₀' hm0).mpr ht
  have hTa : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTb : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have ht0 : 0 ≤ t := by rw [← hmT]; positivity
  let s := T / (2 * N)
  have hTs : T = 2 * (N * s) := by simp only [s]; field_simp
  have hs : s₀ ≤ s := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (le_max_right _ _).trans hT)
  have hsa : s₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hsb : s₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hsc : s₃ ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hsT : s ≤ T := by nlinarith
  have hα := X.pos
  obtain ⟨B, hB, -⟩ := (hscale S X T (hsc.trans hsT)).1
  obtain ⟨A', hA', -⟩ := (hscale S X s hsc).1
  refine ⟨(odds_copy X he ht0 _ y y).1, ?_⟩
  have key : ∃ l, 0 < l ∧ l ≤ T / X.α ∧ ∃ b i j,
      ζ ≤ odds (filmMeasure X) b l (launchSpeed X) (-(κ * B / X.d)) {i} {j} := by
    by_contra! hno
    have h1 := hlike S X T B s A' hTa hB hTs hA' fun l h1 h2 b i j => hno l h1 h2 b i j
    have h2 := hrare S X s A' hsa hA' N hN (T / 4) (η * A' / X.d) 0 (by linarith)
      fun j hj i i' => by
        have h₁ : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
        have h₂ : 0 ≤ ((N:ℝ) - j - 1) * s := mul_nonneg (by linarith) hs0.le
        refine hun S X s A' hsb hA' (T / 4 + ((N:ℝ) - j - 1) * s) _ j (by linarith) ?_ 0 i i'
        rw [physical_coe (by positivity), physical_coe (by linarith)]
        field_simp
        ring
    let W := {w | Good (flat (A' / X.d)) (launchSpeed X) (-(X.physical (T / 4 + N * s) : ℝ))
      (s / X.α) (η * A' / X.d) 0 N (copies X w)}
    change (X.law.prod X.law).real Wᶜ ≤ _ at h1
    change (X.law.prod X.law).real W ≤ _ at h2
    have h3 := measureReal_union_le (μ := X.law.prod X.law) W Wᶜ
    rw [union_compl_self, probReal_univ] at h3
    have h4 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.exp_one_gt_d9])
    linarith
  obtain ⟨l, h1, h2, b, i, j, h3⟩ := key
  have h4 := hret S X T B A hTb hB (by rw [hmT]; exact hA) l h1 h2 b i j h3 e y he
  rwa [hmT] at h4

end TetrominoDeposition.Mix
