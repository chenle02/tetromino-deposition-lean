/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20. Only reachability is used in
the last stage. Adapted from this repository, Ring.Join.LastStage (one_pair and
one_pair_last).
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofStages

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

universe w

open Ages.Noise

lemma staged_pair {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : WeightedSelector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧
      ∀ (u t : ℝ) (top s : Time) (J : ℕ) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → t₀ ≤ t → t ≤ (top : ℝ) → (s : ℝ) + t = top →
        (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        D * B (stageLen t J) ^ 2 ≤ (fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) / 2 →
        (P.prod coins) {q | ¬ ((|(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
            (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹) ∧
            ∃ cs r, Route (N q.1) (Cell.marks (M q.1)) s (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1
              (Ioc s (s + Real.toNNReal (stageLen t J))) cs y r ∧ 0 ≤ r)} ≤
          ENNReal.ofReal (Cst * exp (-u)) + ENNReal.ofReal (2 * (D * B (stageLen t J) ^ 2) + 1) *
            ENNReal.ofReal (exp (-((fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) / 8))) := by
  obtain ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, hst⟩ := staged_bound h hR hc hC hS hD
  refine ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, ?_⟩
  intro u t top s J x y hm hu ht htop hs hJ hxy hρ
  have hh0 : 0 < Real.toNNReal (stageLen t J) :=
    Real.toNNReal_pos.mpr (div_pos (by linarith [hR.1]) (by positivity))
  have hlast := stage_last h s hh0 (fun q => (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1) y (by positivity) hρ
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (hst u t top J x y hm hu ht htop hJ hxy) hlast))
  intro q hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hq ⊢
  by_cases hg : |(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
      (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹
  · exact Or.inr ⟨by rw [abs_sub_comm]; exact hg.1, fun hr => hq ⟨hg, hr⟩⟩
  · exact Or.inl hg

/-- J2 steps 4 and 5 for one pair, with the last stage chosen. Constants C₁, K₂, Cst, ts
are chosen before u, t and the sites. Here α > 0. For u ≥ 1, t ≥ u ts, top = s + t and
|y − x| ≤ D B(t)² there is a J (`last_stage` at ts) with steps ≥ max t₀ t₁ before J,
h_J < 2 m_J ts, the walk's last
cut at s + h_J, and, except with (P × coins)-probability ≤ (Cst + 16) e^{−u}: the walk ends
within D B(h_J)² of y at cost ≤ K₂ B(t) u^{1/(2a)} and a route of weight ≥ 0 joins its
end at s + h_J to y at s. ts = max(t₀, t₁, H, 16/α) with H from `last_scale`. -/
lemma pair_last {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} (hα : 0 < (α : ℝ)) {N : Ω → Counts} {M : Ω → Cell.Bits}
    (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : WeightedSelector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) → (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        ∃ J : ℕ, (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) ∧
          stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
          (1 ≤ J → ((cut top (fun k => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u (stageOf hm k)))
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J - 1) : Time) : ℝ) = s + stageLen t J) ∧
          (P.prod coins) {q | ¬ ((|(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
              (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹) ∧
              ∃ cs r, Route (N q.1) (Cell.marks (M q.1)) s (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1
                (Ioc s (s + Real.toNNReal (stageLen t J))) cs y r ∧ 0 ≤ r)} ≤
            ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, hone⟩ := staged_pair h hR hc hC hS hD
  have ht0 : 1 ≤ t₀ := hR.1
  have hk₁ : 1 ≤ (2 * a)⁻¹ := (one_le_inv₀ (by linarith [hR.2.1])).mpr
    (by linarith [hR.2.2.1, hR.2.2.2.1])
  have hk0 : (0 : ℝ) ≤ (2 * a)⁻¹ := by linarith
  set κ : ℝ := (fraction α : ℝ) with hκdef
  have hκ : 0 < κ := hα
  obtain ⟨H, hH0, hH⟩ := last_scale hR hκ (D := D) (by linarith)
  set ts := max (max t₀ t₁) (max H (16 / κ))
  have hts : 0 < ts := lt_of_lt_of_le (by linarith) ((le_max_left t₀ t₁).trans (le_max_left _ _))
  refine ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, ?_⟩
  intro u t top s x y hm hu ht htop hs hxy
  have htsu : ts ≤ u * ts := le_mul_of_one_le_left hts.le hu
  have htt : 0 ≤ t := by linarith
  obtain ⟨J, hJ1, -, hJ3⟩ := last_stage hC₁ hk0 hu htt hts
  have hlen := stage_len_low hC₁ hk₁ hu hts.le ht hJ1
  have hJ0 : 0 ≤ stageLen t J := by unfold stageLen; positivity
  have hcoe : ((fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) : ℝ) = κ * stageLen t J := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hJ0]
  have hHJ : H ≤ stageLen t J := ((le_max_left _ _).trans (le_max_right _ _)).trans (htsu.trans hlen)
  have hρ := hH _ hHJ
  have hwalk : ∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j :=
    fun j hj => (le_max_left _ _).trans (hJ1 j hj)
  have ht₀t : t₀ ≤ t :=
    ((le_max_left t₀ t₁).trans (le_max_left _ (max H (16 / κ)))).trans (htsu.trans ht)
  have hbound := hone u t top s J x y hm hu ht₀t htop hs hwalk hxy (by rw [hcoe]; exact hρ)
  refine ⟨J, hwalk, hJ3, fun hJ => last_cut hC₁ hk0 hu htt hm hs hJ, hbound.trans ?_⟩
  -- the last-stage term is at most 16 e^{−u}
  set yv := κ * stageLen t J
  have hy0 : 0 ≤ yv := by positivity
  have hy16 : 16 * u ≤ yv := by
    have h16 : 16 / κ ≤ ts := (le_max_right _ _).trans (le_max_right _ _)
    have : κ * (u * ts) ≤ yv := mul_le_mul_of_nonneg_left hlen hκ.le
    have : 16 ≤ κ * ts := by rw [div_le_iff₀ hκ] at h16; linarith
    nlinarith
  rw [hcoe]
  have hρ0 : 0 ≤ D * B (stageLen t J) ^ 2 := by positivity
  rw [← ENNReal.ofReal_mul (by linarith)]
  have h2 : (2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8)) ≤ 16 * exp (-u) :=
    calc (2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8))
        ≤ (yv + 1) * exp (-(yv / 8)) :=
          mul_le_mul_of_nonneg_right (by simp only [yv]; linarith) (exp_pos _).le
      _ ≤ 16 * exp (-(yv / 16)) := exp_absorb yv
      _ ≤ 16 * exp (-u) := by gcongr; linarith
  calc ENNReal.ofReal (Cst * exp (-u)) +
        ENNReal.ofReal ((2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8)))
      ≤ ENNReal.ofReal (Cst * exp (-u)) + ENNReal.ofReal (16 * exp (-u)) := by
        gcongr
    _ = ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end TetrominoDeposition.Sh.Upright.Joins
