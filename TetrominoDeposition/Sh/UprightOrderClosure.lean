/-
Le Chen. T:sh-order, I16 proved: the order t^(2/3) of the variance of the bar's flat
column at every real age. Book, Chapter 20. The bar's copy of `RealAgesClosure`.
-/
module

public import TetrominoDeposition.Sh.UprightOrderTarget
public import TetrominoDeposition.Sh.UprightSquaresClosure
public import TetrominoDeposition.Sh.UprightReplacementClosure
public import TetrominoDeposition.Sh.RealAgesClosure

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

/-- From b(t)² to the variance of the height, by the comparison of deviations in I9. -/
theorem Upright.Age.height_order {b : ℝ → ℝ} {k K T : ℝ} (hB : ∀ t, 0 < t → 0 < b t)
    (hv : Upright.Inverse.HeightVariance.{u}) (hp : Upright.Preliminary.{u} b) (hk : 0 < k)
    (hkK : k ≤ K)
    (h : ∀ t : ℝ, T ≤ t → k * t ^ (2 / 3 : ℝ) ≤ b t ^ 2 ∧ b t ^ 2 ≤ K * t ^ (2 / 3 : ℝ)) :
    TwoPieces.FlowOrder.{u} TwoPieces.barMark := by
  obtain ⟨-, c, C, t₀, -, c0, C0, h0, -, H⟩ := hp
  have K0 := hk.trans_le hkK
  refine ⟨min (16 * (c ^ 2 * k)) (16 * (C ^ 2 * K)), 16 * (C ^ 2 * K), max t₀ T, by positivity,
    min_le_right _ _, h0.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N hN t ht
  have t1 : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans ht
  obtain ⟨-, -, -, low, up⟩ := H Ω P N hN t t1
  obtain ⟨b1, b2⟩ := h t ((le_max_right _ _).trans ht)
  obtain ⟨m, e⟩ := hv Ω P N hN t
  have p := hB t (by linarith)
  have q := Real.sq_sqrt (variance_nonneg (Upright.height N t) P)
  have e' : √(variance (Upright.height N t) P) =
      4 * √(variance (Upright.field N t 0 0) P) := by rw [e]; ring
  have v : variance (Upright.height N t) P =
      16 * √(variance (Upright.field N t 0 0) P) ^ 2 := by rw [← q, e']; ring
  refine ⟨m, ?_, ?_⟩
  · change _ ≤ variance (Upright.height N t) P
    rw [v]
    calc min (16 * (c ^ 2 * k)) (16 * (C ^ 2 * K)) * (t : ℝ) ^ (2 / 3 : ℝ)
        ≤ 16 * (c ^ 2 * k) * (t : ℝ) ^ (2 / 3 : ℝ) := by gcongr; exact min_le_left _ _
      _ = 16 * (c ^ 2 * (k * (t : ℝ) ^ (2 / 3 : ℝ))) := by ring
      _ ≤ 16 * (c ^ 2 * b t ^ 2) := by gcongr
      _ = 16 * (c * b t) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · change variance (Upright.height N t) P ≤ _
    rw [v]
    calc 16 * √(variance (Upright.field N t 0 0) P) ^ 2 ≤ 16 * (C * b t) ^ 2 := by gcongr
      _ = 16 * (C ^ 2 * b t ^ 2) := by ring
      _ ≤ 16 * (C ^ 2 * (K * (t : ℝ) ^ (2 / 3 : ℝ))) := by gcongr
      _ = _ := by ring

/-- **I16.** -/
theorem uprightOrder : UprightOrder.{u} := by
  intro hz hf hq hI hm
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  swap
  · exact ⟨1, 1, 1, one_pos, le_rfl, le_rfl, fun Ω _ P i N hN => (ex ⟨Ω, _, P, i, N, hN⟩).elim⟩
  obtain ⟨Ω, _, P, _, N, hN⟩ := ex
  obtain ⟨a, -, -, -, g', a0, -, -, -, -, -, laws⟩ := hz
  obtain ⟨σ, att, -, past⟩ := laws 0 (by simpa using a0.le)
  have hσ : UprightProfile.{u} σ := ⟨att, past⟩
  obtain ⟨g, -, ⟨-, b, hb⟩, hv, all⟩ := id hI
  obtain ⟨⟨C, c, t₀, hC, hc, -, tails⟩, ⟨c', C', t₂, hc', hC', -, steer⟩, -, pre⟩ := all b hb
  have pos : ∀ t, 0 < t → 0 < b t := hb.1
  obtain ⟨_, -, osc, inv, δ, D, d0, d1, mix, step, ν, _, walk, oν⟩ := uprightWalk.2 hq hm σ hσ
  have sq := uprightSquares hf hq hI σ hσ
  obtain ⟨p, k, t₄, p0, k0, low⟩ : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t := by
    obtain ⟨a, k, -, s₀, ha, hk, -, hs, ratio, -⟩ := id pre
    exact Upright.Age.lower_power ha hk hs pos ratio
  obtain ⟨d, d₀, ε, e, K, e1, e2, e3, e4, K0, cmp⟩ :=
    uprightReplacement hq σ hσ sq δ D d0 d1 mix step (fun n => b n) p k p0 k0
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop t₄ |>.mono fun n hn => low n hn)
  obtain ⟨T, -, scale⟩ := Upright.Age.slab_scale hb
  obtain ⟨k', K', T', k1, kK, -, ord⟩ := RealAge.scale_order hb (ρ := 3/4)
    (by constructor <;> norm_num) one_le_two hC hc (scale (max T t₀) (le_max_left _ _)) att.2.1
    osc inv step.1 walk oν e1 e2 e3 e4 ⟨K, K0, cmp.mono fun n h I hI hs f => h ν walk I hI hs f⟩
    hN (Upright.Age.slab_tails hN (le_max_right _ _) tails)
    hC' hc' (Upright.Age.directions (t₀ := t₂) hN fun t ht => by
      obtain ⟨choose, meas, h⟩ := steer t ht
      exact ⟨choose, meas, h Ω P N hN⟩)
  exact Upright.Age.height_order pos hv pre k1 kK ord

end TetrominoDeposition.Sh
