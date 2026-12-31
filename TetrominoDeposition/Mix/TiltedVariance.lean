/-
Le Chen. Towards L:mix-a38: the variance on the space of films, where the
intervals are redrawn one at a time, from a bound on the good points. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedFilm
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages (Diagram)
open Graphical Cell Cell.Chord
open PathMotion (runs)
open Shells.Tilted (renew renew_mp blend blend_mp variance_exchange decrease_moment split_integral)
open Shells.HistoryJoin (pull_bad)

lemma power_small {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ) ^ 6 * (2 * Real.exp (-m) + (1 + m) * (m:ℝ) ^ (-14 : ℝ)) ≤ 1442 := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx₀ : (0:ℝ) < m := by linarith
  have h₁ : (m:ℝ) ^ 6 * Real.exp (-m) ≤ 720 := by
    have h := Real.pow_div_factorial_le_exp (m:ℝ) hx₀.le 6
    rw [div_le_iff₀ (by positivity)] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    norm_num [Nat.factorial] at h
    linarith
  have h₂ : (m:ℝ) ^ 6 * ((1 + m) * (m:ℝ) ^ (-14 : ℝ)) ≤ 2 := by
    have e : (m:ℝ) ^ (-14 : ℝ) = ((m:ℝ) ^ 14)⁻¹ := by
      rw [Real.rpow_neg hx₀.le]
      congr 1
      exact_mod_cast Real.rpow_natCast (m:ℝ) 14
    rw [e, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (m:ℝ) ^ 6 * (1 + m) ≤ (m:ℝ) ^ 6 * (m + m) := by gcongr
      _ = 2 * (m:ℝ) ^ 7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) two_pos.le
  calc _ = 2 * ((m:ℝ) ^ 6 * Real.exp (-m)) + (m:ℝ) ^ 6 * ((1 + m) * (m:ℝ) ^ (-14 : ℝ)) := by ring
    _ ≤ _ := by linarith

/-- The variance on films, from the bound W on the good points. -/
lemma film_variance {Y : Diagram Film} (hN : Y.N = frames) (hB : Y.B = flags) {m : ℕ}
    {r A w a H W : ℝ} (hm : 1 ≤ m) (hr : 0 ≤ r) (hA : 0 < A) (hW : 0 ≤ W) {G₁ G₂ : Set Film}
    (h₁ : Y.law.real G₁ᶜ ≤ 2 * Real.exp (-m)) (h₂ : Y.law.real G₂ᶜ ≤ (m:ℝ) ^ (-14 : ℝ))
    (hZ : AEMeasurable (fun f => Y.score 0 (m * r) w 0 f - a) Y.law)
    (hZ₂ : MemLp (fun f => Y.score 0 (m * r) w 0 f - a) 2 Y.law)
    (hZ₄ : Integrable (fun f => (Y.score 0 (m * r) w 0 f - a) ^ 4) Y.law)
    (hH : ∫ f, (Y.score 0 (m * r) w 0 f - a) ^ 4 ∂Y.law ≤ H * (m * A) ^ 4)
    (hgood : ∀ (f : Film) (g : ℕ → Film), readyFilm f → (∀ i < m, readyFilm (g i)) →
      f ∈ G₁ → f ∈ G₂ → (∀ i < m, g i ∈ G₂) →
      (∀ i < m, ∀ j < m, j ≠ i → ∀ (l : List ℤ) (x y q : ℤ),
        runs Y f (j * r) ((j+1:ℕ) * r) l x y q → runs Y (g i) (j * r) ((j+1:ℕ) * r) l x y q) →
      ∑ i ∈ Finset.range m, max 0 ((Y.score 0 (m * r) w 0 f - a) -
        (Y.score 0 (m * r) w 0 (g i) - a)) ^ 2 ≤ W) :
    variance (fun f => Y.score 0 (m * r) w 0 f - a) Y.law ≤ W + (1442 + 16 * H) * A ^ 2 := by
  have hc : MarkedClocks Y.α Y.law frames flags := hN ▸ hB ▸ Y.clocks
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx₀ : (0:ℝ) < m := by linarith
  let ρ := Y.law
  let s : Time := Y.physical r
  let Z : Film → ℝ := fun f => Y.score 0 (m * r) w 0 f - a
  let R : ℕ → Film × Film → Film := fun i p => renew (i * s) s p.1 p.2
  have hR : ∀ i, MeasurePreserving (R i) (ρ.prod ρ) ρ := fun i => renew_mp hc _ _
  have hfst : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hready := film_ready hc
  let Bad : Set (Film × Film) := (Prod.fst ⁻¹' G₁ᶜ ∪ Prod.fst ⁻¹' G₂ᶜ) ∪
    ⋃ i ∈ Finset.range m, R i ⁻¹' G₂ᶜ
  have hpull : ∀ {g : Film × Film → Film}, MeasurePreserving g (ρ.prod ρ) ρ → ∀ E : Set Film,
      (ρ.prod ρ).real (g ⁻¹' E) ≤ ρ.real E := fun hg E =>
    pull_bad hg (Filter.Eventually.of_forall fun w hw => hw)
  have hBad : (ρ.prod ρ).real Bad ≤
      2 * Real.exp (-m) + (1 + m) * (m:ℝ) ^ (-14 : ℝ) := by
    have h₃ : (ρ.prod ρ).real (⋃ i ∈ Finset.range m, R i ⁻¹' G₂ᶜ) ≤ m * (m:ℝ) ^ (-14 : ℝ) := by
      refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (hpull (hR i) _).trans h₂).trans
          (le_of_eq ?_))
      rw [Finset.card_range, nsmul_eq_mul]
    refine (measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((hpull hfst _).trans h₁) ((hpull hfst _).trans h₂))) h₃).trans
        (le_of_eq (by ring)))
  let F : Film × Film → ℝ := fun p => ∑ i ∈ Finset.range m, max 0 (Z p.1 - Z (R i p)) ^ 2
  have hF : ∀ᵐ p ∂(ρ.prod ρ), p ∉ Bad → F p ≤ W := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hready,
      ae_all_iff.2 fun i => (hR i).quasiMeasurePreserving.ae hready] with p h₃ h₄ hp
    obtain ⟨hp₁, hp₂⟩ := not_or.1 hp
    obtain ⟨hp₃, hp₄⟩ := not_or.1 hp₁
    refine hgood p.1 (fun i => R i p) h₃ (fun i _ => h₄ i) (not_not.1 hp₃) (not_not.1 hp₄)
      (fun i hi => not_not.1 fun h => hp₂ (mem_biUnion (Finset.mem_range.2 hi) h)) ?_
    intro i _ j _ hij l x y q hl
    exact runs_renew hN hB hr hij (h₄ i) h₃ hl
  obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := decrease_moment hc hZ hZ₄ m s
  let l := (m:ℝ) ^ 6 * A ^ 2
  have hl : 0 < l := by positivity
  have hsplit := split_integral (μ := ρ.prod ρ) (F := F) (Bad := Bad) hW hl hi₂ hi₃ hF
  have hvar : variance Z ρ ≤ ∫ p, F p ∂(ρ.prod ρ) := by
    refine (variance_exchange hc hZ₂ m s ?_).trans (le_of_eq ?_)
    · filter_upwards [(blend_mp hc (m * s)).quasiMeasurePreserving.ae hready,
        (measurePreserving_snd (μ := ρ) (ν := ρ)).quasiMeasurePreserving.ae hready] with p h₃ h₄
      refine congrArg (· - a) (score_early hN hB h₃ h₄ ?_ w)
      rw [physical_nat Y hr]
      exact early_attach _ _ _
    · exact (integral_finsetSum _ fun i hi => hi₁ i (Finset.mem_range.1 hi)).symm
  have hb₁ : l * (ρ.prod ρ).real Bad ≤ 1442 * A ^ 2 := by
    calc _ ≤ l * (2 * Real.exp (-m) + (1 + m) * (m:ℝ) ^ (-14 : ℝ)) :=
          mul_le_mul_of_nonneg_left hBad hl.le
      _ = (m:ℝ) ^ 6 * (2 * Real.exp (-m) + (1 + m) * (m:ℝ) ^ (-14 : ℝ)) * A ^ 2 := by
          simp only [l]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (power_small hm) (sq_nonneg A)
  have hb₂ : (∫ p, F p ^ 2 ∂(ρ.prod ρ)) / l ≤ 16 * H * A ^ 2 := by
    rw [div_le_iff₀ hl]
    calc _ ≤ 16 * (m:ℝ) ^ 2 * (H * (m * A) ^ 4) :=
          hi₄.trans (mul_le_mul_of_nonneg_left hH (by positivity))
      _ = _ := by simp only [l]; ring
  calc variance Z ρ ≤ W + l * (ρ.prod ρ).real Bad + (∫ p, F p ^ 2 ∂(ρ.prod ρ)) / l :=
        hvar.trans hsplit
    _ ≤ W + 1442 * A ^ 2 + 16 * H * A ^ 2 := by linarith
    _ = _ := by ring

/-- For the few numbers m below m₀ the fourth moment is enough. -/
lemma variance_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {H M : ℝ} (hM : 0 < M) (hZ : AEMeasurable Z μ)
    (h₄ : Integrable (fun ω => Z ω ^ 4) μ) (hH : ∫ ω, Z ω ^ 4 ∂μ ≤ H * M ^ 4) :
    MemLp Z 2 μ ∧ variance Z μ ≤ (1 + H) * M ^ 2 := by
  have hp : ∀ ω, Z ω ^ 2 ≤ M ^ 2 + Z ω ^ 4 / M ^ 2 := fun ω => by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Z ω ^ 2 - M ^ 2), sq_nonneg (Z ω * M), sq_nonneg (Z ω ^ 2),
      sq_nonneg (M ^ 2)]
  have hb : Integrable (fun ω => M ^ 2 + Z ω ^ 4 / M ^ 2) μ :=
    (integrable_const _).add (h₄.div_const _)
  have hi : Integrable (fun ω => Z ω ^ 2) μ :=
    hb.mono' (hZ.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp ω)
  have hZ₂ : MemLp Z 2 μ := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hi
  refine ⟨hZ₂, (variance_le_expectation_sq hZ.aestronglyMeasurable).trans ?_⟩
  refine (integral_mono hi hb hp).trans ?_
  rw [integral_add (integrable_const _) (h₄.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h₅ : (∫ ω, Z ω ^ 4 ∂μ) / M ^ 2 ≤ H * M ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ H * M ^ 4 := hH
      _ = _ := by ring
  linarith

end TetrominoDeposition.Mix.TiltedVariance
