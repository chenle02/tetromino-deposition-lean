/-
Le Chen. The shortfall of L:mix-a9 with common constants, on every
interval of time and at every centre. Book, Chapter 19, proof of L:mix-a9.
-/
module

public import TetrominoDeposition.Mix.DeviationClosure
public import TetrominoDeposition.Mix.WeakProduct
public import TetrominoDeposition.Cell.ShortfallSite
public import TetrominoDeposition.Cell.ShortfallFluctuation
public import TetrominoDeposition.Ages.ScoreSupplyVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- One short window at zero. The flat score is low, its oscillation is small, and no path exceeds
the level u A less its penalty. The convex combination of the two bounds has a gain and a
penalty. -/
lemma short_window {s A δ θ u ρ : ℝ} {n : ℕ} (hs : 0 ≤ s) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (he : θ * (u + δ) = δ / 2)
    (h₁ : ρ ≤ X.law.real {ω | X.score 0 s 0 0 ω < s * X.speed 0 - 2 * δ * A})
    (h₂ : X.law.real {ω | δ * A < Gaussian.oscillation n 0 (fun i => X.score 0 s 0 i ω)} ≤ ρ / 4)
    (h₃ : X.law.real (X.excess 0 s (1 / A) A 0 s u (-(n:ℤ)) n) ≤ ρ / 4) :
    ρ / 2 ≤ X.law.real (weakOn X 0 s (s * X.speed 0 - δ / 2 * A) (θ / 2 / A) n 0) := by
  set W := weakOn X 0 s (s * X.speed 0 - δ / 2 * A) (θ / 2 / A) n 0
  set F := {ω | δ * A < Gaussian.oscillation n 0 (fun i => X.score 0 s 0 i ω)}
  set K := X.excess 0 s (1 / A) A 0 s u (-(n:ℤ)) n
  have h : X.law.real {ω | X.score 0 s 0 0 ω < s * X.speed 0 - 2 * δ * A} ≤
      X.law.real (W ∪ (F ∪ K)) := by
    refine real_event_le ?_
    filter_upwards [(kernel (X := X)).1] with ω hg hω
    by_cases hF : ω ∈ F
    · exact Or.inr (Or.inl hF)
    by_cases hK : ω ∈ K
    · exact Or.inr (Or.inr hK)
    refine Or.inl fun x y q hy hq => ?_
    rw [Int.cast_zero, sub_zero, abs_le] at hy
    have y1 : -(n:ℤ) ≤ y := by exact_mod_cast hy.1
    have y2 : y ≤ (n:ℤ) := by exact_mod_cast hy.2
    have a₁ : q ≤ X.score 0 s 0 y ω := hq.le_score hg.1 hg.2
    have a₂ := (le_abs_self _).trans (Finset.le_sup' (s := Gaussian.radius n)
      (fun i => |X.score 0 s 0 (0+i) ω - X.score 0 s 0 0 ω|) (Finset.mem_Icc.2 ⟨y1, y2⟩))
    rw [zero_add] at a₂
    have a₃ : Gaussian.oscillation n 0 (fun i => X.score 0 s 0 i ω) ≤ δ * A := not_lt.1 hF
    have a₄ : q - s * X.speed 0 + 1 / A / 2 * |(x:ℝ) - y| ≤ u * A := by
      refine not_lt.1 fun hc => hK ⟨s, ⟨hs, le_rfl⟩, y, ⟨y1, y2⟩, x, q, ?_, ?_⟩
      · rwa [sub_self]
      · rwa [zero_mul, sub_zero]
    have c := ScaleShortfall.combine (δ := δ) (b := A) (r := q - s * X.speed 0)
      (D := |(x:ℝ) - y|) hθ hθ' he
      (by change _ < _ at hω; unfold Gaussian.oscillation at a₃; linarith)
      (by rw [show |(x:ℝ) - y| / (2 * A) = 1 / A / 2 * |(x:ℝ) - y| by ring]; exact a₄)
    rw [show θ / 2 * |(x:ℝ) - y| / A = θ / 2 / A * |(x:ℝ) - y| by ring] at c
    linarith
  have b₁ := measureReal_union_le (μ := X.law) W (F ∪ K)
  have b₂ := measureReal_union_le (μ := X.law) F K
  linarith

end OneDiagram

/-- **The shortfall of L:mix-a9 with common constants.** -/
theorem uniformShortfall.{v} (hS : UniformScale.{v}) (hf : UniformFlatOscillation.{v})
    (hd : UniformDisplacement.{v}) (hv : UniformDeviation.{v}) : UniformShortfall.{v} := by
  obtain ⟨O, hf⟩ := hf
  obtain ⟨D₁, b, U, D0, b0, U0, hd⟩ := hd
  obtain ⟨c, _, s₁, c0, _, h₁, hv⟩ := hv
  let ρ := c / (4 * (8 * D₁ ^ 2 / c))
  have ρ0 : 0 < ρ := by positivity
  let δ := c / 16
  have δ0 : 0 < δ := by positivity
  have C0 : 0 < max (O 4) 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨l', l0', hl'⟩ := Shortfall.choose_size (show 0 < ρ / 4 by positivity) δ0 C0
  let l := min l' 1
  have l0 : 0 < l := lt_min l0' one_pos
  have hl : max (O 4) 1 * l ^ 2 ≤ ρ / 4 * δ ^ 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0.le (min_le_left _ _) 2) C0.le).trans hl'
  obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 < u ∧ U * Real.exp (-(b * u)) ≤ ρ / 4 := by
    have t : Filter.Tendsto (fun u : ℝ => U * Real.exp (-(b * u))) Filter.atTop (nhds (U * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop b0)).const_mul U
    rw [mul_zero] at t
    obtain ⟨u, h, h0⟩ := ((t.eventually (ge_mem_nhds (show 0 < ρ / 4 by positivity))).and
      (Filter.eventually_gt_atTop 0)).exists
    exact ⟨u, h0, h⟩
  let θ := δ / 2 / (u + δ)
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hθ : θ * (u + δ) = δ / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s₂, -, hS⟩ := scale_beyond hS (2 / l)
  refine ⟨δ / 2, θ / 2, max s₁ s₂, by positivity, by positivity, h₁.trans (le_max_left _ _),
    fun D hD => ⟨(ρ / 2) ^ (Shortfall.indices l D).card, by positivity,
      fun S _ X s A hs hA e z he => ?_⟩⟩
  have s1 : 1 ≤ s := h₁.trans ((le_max_left _ _).trans hs)
  have s0 : 0 ≤ s := zero_le_one.trans s1
  have A0 := hA.scale_pos
  have hA2 : 2 / l ≤ A := hS S X s A ((le_max_right _ _).trans hs) hA
  obtain ⟨n1, nl, -⟩ := Shortfall.size l0 hA.1 hA2
  rw [shortfallOn_eq]
  obtain ⟨m, e₁⟩ := weakOn_law X he s0 (s * X.speed 0 - δ / 2 * A) (θ / 2 / A) (D * A ^ 2) z
  refine ⟨m, ?_⟩
  rw [e₁]
  refine weak_product X l0 hD hA.1 hA2 s0 (by positivity) ?_
  obtain ⟨hex, hr⟩ := hd S X s A s1 hA
  obtain ⟨-, i2, j2⟩ := hr s s0 le_rfl
  obtain ⟨h2, hc, -⟩ := hv S X s A ((le_max_left _ _).trans hs) hA
  refine short_window X s0 θ0 θ1 hθ ?_ ?_ ?_
  · exact Shortfall.site A0 c0 (by positivity) (h2.integrable one_le_two)
      ((Ages.ScoreSupply.speed X 0).1 s s0) hc i2 (j2.trans_eq (mul_pow _ _ _))
  · obtain ⟨i4, j4⟩ := hf S X s s0 4 ⌊l * A ^ 2⌋₊ 0 (by norm_num) n1
    refine Shortfall.fluctuation A0 δ0 C0 hl nl i4 (j4.trans ?_)
    rw [show (((4:ℕ):ℝ) / 2) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (hex u u0 _ _ (by omega) ?_).trans hu
    push_cast
    have : l * A ^ 2 ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg A)
    linarith

end TetrominoDeposition.Mix
