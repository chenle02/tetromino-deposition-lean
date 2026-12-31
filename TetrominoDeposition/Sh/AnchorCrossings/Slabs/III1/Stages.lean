/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/OnePair.lean for the square word
length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Selector

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding Selector selector_moments stages_bound
universe w

/-- J2 step 4. With a Selector family and E:tt-R, the staged walk from x (|x − y| ≤ D B(t)²) toward
y is within D B(h_J)² of y after the stages before J, at cost ≤ K₂ B(t) u^{k₁} (k₁ = 1/(2a)),
except with probability ≤ Cst e^{-u} on Ω × coins. C₁, K₂, Cst come before u, t, the sites and the
space's data (G1). -/
lemma stages_bound {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧
      ∀ (u t : ℝ) (top : Time) (J : ℕ) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → t₀ ≤ t → t ≤ (top : ℝ) →
        (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        (P.prod coins) {q | ¬ (|(y : ℝ) - (stagedWalk
            (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤
              D * B (stageLen t J) ^ 2 ∧
            (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤
              K₂ * B t * u ^ (2 * a)⁻¹)} ≤
          ENNReal.ofReal (Cst * exp (-u)) := by
  have ht0 : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hb2 : b < 1 / 2 := hR.2.2.2.1
  have hab : a < b := hR.2.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  set k₁ : ℝ := (2 * a)⁻¹ with hk₁_def
  have hk₁ : 1 ≤ k₁ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  set lam : ℝ := min (c / 2) (c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)))
  have hl : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set ρ : ℝ≥0∞ := ENNReal.ofReal (1 - c * lam / 4)
  have hρ : ρ < 1 := by
    simp only [ρ]
    rw [ENNReal.ofReal_lt_one]
    nlinarith
  set K' : ℝ≥0∞ := ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ρ)⁻¹
  have hK'fin : K' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne')
  obtain ⟨m₀, hm₀1, hm₀⟩ := stage_rate (A := D * R ^ 2) (by positivity) hc hb2
  obtain ⟨C₁', hC₁'1, hC₁'⟩ := stage_count (κ := lam * D / R ^ 2) ha (by positivity)
  set C₁ := max C₁' m₀
  have hC₁ : 1 ≤ C₁ := hC₁'1.trans (le_max_left _ _)
  obtain ⟨K₂, hK₂0, hK₂⟩ := stages_cost (C := C) hR hc hC₁ hk₁
  refine ⟨C₁, K₂, (2 + K'.toReal) * 2, hC₁, hK₂0, by positivity, ?_⟩
  intro u t top J x y hm hu ht htop hJ hxy
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  set m := stageCount C₁ k₁ u with hm_def
  set l : ℕ → Time := fun j => Real.toNNReal (stepLen t C₁ k₁ u j) with hl_def
  set Fj := fun j => guardSel F t₁ (l j) with hFj_def
  have hts : ∀ j < J, t₀ ≤ stepLen t C₁ k₁ u j := fun j hj => (le_max_left _ _).trans (hJ j hj)
  have hlj : ∀ j < J, ((l j : Time) : ℝ) = stepLen t C₁ k₁ u j := fun j hj =>
    Real.coe_toNNReal _ (by linarith [hts j hj])
  have hlt₀ : ∀ j < J, t₀ ≤ ((l j : Time) : ℝ) := fun j hj => by rw [hlj j hj]; exact hts j hj
  have hlt₁ : ∀ j < J, t₁ ≤ ((l j : Time) : ℝ) := fun j hj => by
    rw [hlj j hj]; exact (le_max_right _ _).trans (hJ j hj)
  have hBl : ∀ j < J, 0 < B (l j) := fun j hj => hR.2.2.2.2.2.1 _ (hlt₀ j hj)
  have hFj : ∀ j < J, Fj j = F (l j) := fun j hj => by simp [Fj, guardSel, hlt₁ j hj]
  have hFm : ∀ j τ, Measurable (Fj j τ) := by
    intro j τ
    simp only [Fj, guardSel]
    split_ifs with h'
    · exact (hS _ h').1 τ
    · exact measurable_const
  have hFc : ∀ j τ x x' θ, Cell.atCut (l j) x = Cell.atCut (l j) x' →
      Fj j τ (x, θ) = Fj j τ (x', θ) := by
    intro j τ x x' θ e
    simp only [Fj, guardSel]
    split_ifs with h'
    · exact (hS _ h').2.1 τ x x' θ e
    · rfl
  have hk0 : (0 : ℝ) ≤ k₁ := by linarith
  have hmR : ∀ j, (1 : ℝ) ≤ m j := fun j => by exact_mod_cast stageCount_pos hC₁ hk0 hu j
  have hmC : ∀ j, C₁ * (u + j) ^ k₁ ≤ m j := fun j => Nat.le_ceil _
  have hx1 : ∀ j : ℕ, (1 : ℝ) ≤ (u + j) ^ k₁ := fun j =>
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hk0
  have hfill : ∀ j < J, 2 * (m j : ℝ) * ((l j : Time) : ℝ) = stageLen t j := fun j hj => by
    rw [hlj j hj]; linarith [stage_fill hC₁ hk0 hu t j]
  have hnext : ∀ j < J, (m j : ℝ) * ((l j : Time) : ℝ) = stageLen t (j + 1) := fun j hj => by
    rw [hlj j hj, stage_fill hC₁ hk0 hu t j]; simp only [stageLen, pow_succ]; ring
  -- the moments of each stage's selector
  have mom := fun j (hj : j < J) k τ =>
    selector_moments h hS (hlt₁ j hj) (hBl j hj) hc.le k τ
  have hfit : ∑ i ∈ Finset.range (cumul m J), l (stageOf hm i) ≤ top := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, sum_stages hm (fun j => ((l j : Time) : ℝ)) J]
    have e : ∑ j ∈ Finset.range J, (m j : ℝ) * ((l j : Time) : ℝ) =
        ∑ j ∈ Finset.range J, stageLen t j / 2 :=
      Finset.sum_congr rfl fun j hj => by linarith [hfill j (Finset.mem_range.mp hj)]
    rw [e, stages_used]
    have : 0 ≤ stageLen t J := div_nonneg (by linarith) (by positivity)
    linarith
  have hRm : ∀ j < J, D * B (stageLen t j) ^ 2 / B (l j) ^ 2 ≤ c * m j / 4 := fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).1
    rw [hfill j hj] at sc
    refine sc.trans (hm₀ _ ?_)
    calc m₀ ≤ C₁ := le_max_right _ _
      _ ≤ C₁ * (u + j) ^ k₁ := le_mul_of_one_le_right (by linarith) (hx1 j)
      _ ≤ m j := hmC j
  have hfail : ∀ j < J, 2 * (u + j) ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) :=
    fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).2
    rw [hnext j hj] at sc
    have hcount := hC₁' (u + j) (m j) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) _)) (hmC j))
    calc 2 * (u + j) ≤ lam * D / R ^ 2 * (m j : ℝ) ^ (2 * a) := hcount
      _ = lam * (D * (m j : ℝ) ^ (2 * a) / R ^ 2) := by ring
      _ ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) := by gcongr
  have SW := stages_walk hM hm J Fj hFm l hFc (fun j => ((l j : Time) : ℝ) * v) top y x hfit
    hUm hUi hXU hc hl hlk hlc (fun j => B (l j) ^ 2) (fun j hj => pow_pos (hBl j hj) 2)
    (fun j hj k τ => by simp only [hFj j hj]; exact (mom j hj k τ).1)
    (fun j => D * B (stageLen t j) ^ 2) hRm (fun j => c / B (l j))
    (fun j => B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))
    (fun j hj => div_pos hc (hBl j hj)) C
    (fun j hj k τ => by simp only [hFj j hj]; exact (mom j hj k τ).2)
  -- the sum of the cost levels
  have sumT : ∑ j ∈ Finset.range J, B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)) ≤
      K₂ * B t * u ^ k₁ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      (hK₂ u t (max t₀ t₁) J hu ht (le_max_left _ _) hJ)
    rw [hlj j (Finset.mem_range.mp hj)]
  -- the event of the statement lies in that of `stages_walk`
  have hcum0 : cumul m 0 = 0 := by simp [cumul]
  refine le_trans (measure_mono ?_) (SW.trans ?_)
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    refine ⟨?_, fun hgood => hq ⟨hgood.1, ?_⟩⟩
    · rw [hcum0]
      simpa [walkG, stageLen] using hxy
    · have h2 := hgood.2
      rw [hcum0] at h2
      simp only [walkG, sub_zero] at h2
      exact h2.trans sumT
  · -- the probabilities
    set e : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (exp (-(2 * (u + j))))
    have term : ∀ j ∈ Finset.range J,
        (1 + K') * ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) +
          ENNReal.ofReal C ^ m j * ENNReal.ofReal (exp (-(c / B (l j) *
            (B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))))) ≤ (2 + K') * e j := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have a1 : ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) ≤
          e j := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hfail j hj']))
      have a2 := cost_tail (s := 2 * (u + j)) (hBl j hj') hc (C := C) (m j)
      calc _ ≤ (1 + K') * e j + e j := add_le_add (by gcongr) a2
        _ = (2 + K') * e j := by ring
    have hsum : ∑ j ∈ Finset.range J, e j ≤ ENNReal.ofReal (2 * exp (-u)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (geom_tail (by linarith) J)
    calc ∑ j ∈ Finset.range J, ((1 + K') * ENNReal.ofReal (exp (-(lam *
            (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) +
          ENNReal.ofReal C ^ m j * ENNReal.ofReal (exp (-(c / B (l j) *
            (B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))))))
        ≤ ∑ j ∈ Finset.range J, (2 + K') * e j := Finset.sum_le_sum term
      _ = (2 + K') * ∑ j ∈ Finset.range J, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 + K') * ENNReal.ofReal (2 * exp (-u)) := by gcongr
      _ = ENNReal.ofReal ((2 + K'.toReal) * 2 * exp (-u)) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 + K'.toReal),
            ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK'fin,
            ENNReal.ofReal_ofNat]

end TetrominoDeposition.Sh.Crossing.Slab.III1
