/-
Le Chen. **L:goe-step** for two abstract kernels, with the conclusion of L:goe-gap as a
hypothesis, and both lemmas together. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Unfold
public import TetrominoDeposition.Goe.Jump.Window
public import TetrominoDeposition.Goe.Jump.Gap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

section Means

variable {Ω₁ Ω₂ Ω S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ}

lemma pairMean_meas (T : Tests ψ φ C) {X : Type*} [MeasurableSpace X] (κ : Measure Ker)
    (β : Measure Path) [IsProbabilityMeasure κ] [IsProbabilityMeasure β] (M : ℝ) {U : X → Path}
    {V : X → Fin m → Path} (hU : Measurable U) (hV : ∀ i, Measurable fun a => V a i) :
    Measurable fun a => pairMean ψ φ κ β M (U a) (V a) := by
  have h : Measurable fun p : X × (Ker × Path) =>
      duo ψ φ (inner M) (outer M) (U p.1) (V p.1) p.2.2 (out p.2.1 p.2.2) :=
    duo_comp T.cψ T.cφ (hU.comp measurable_fst) (fun i => (hV i).comp measurable_fst)
      (measurable_snd.comp measurable_snd) (act_comp (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd) _ _)
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma pairMean_bound (T : Tests ψ φ C) (κ : Measure Ker) (β : Measure Path)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure β] (M : ℝ) (U : Path) (V : Fin m → Path) :
    |pairMean ψ φ κ β M U V| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := κ.prod β) (C := C)
    (f := fun z => duo ψ φ (inner M) (outer M) U V z.2 (out z.1 z.2)) (.of_forall fun z =>
      T.bound _ _)
  simpa [pairMean] using this

/-- The mean over the middle kernel and the input is taken first. -/
lemma mean_eq (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) (ev₂ : ShortEvolution P₂ K₂ Q B) {τ h s : ℝ} (t0 : 0 < τ)
    (t1 : τ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1) (T : Tests ψ φ C) (M : ℝ)
    (y : Fin m → ℝ) :
    ∫ z : (Ω₁ × Ω) × (Ω₂ × S), duo ψ φ (inner M) (outer M)
        (pathQ fun x => K₁ τ z.1.1 x 0) (fun i => pathQ (K₂ s z.2.1 (y i))) (pathQ (B z.2.2))
        (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))) ∂(P₁.prod P).prod (P₂.prod Q) =
      ∫ p : Ω₁ × Ω₂, pairMean ψ φ (kerAt P K h) (pathLaw Q B) M (pathQ fun x => K₁ τ p.1 x 0)
        (fun i => pathQ (K₂ s p.2 (y i))) ∂P₁.prod P₂ := by
  have mU := (slice_meas (ev₁.kernel.measurable τ t0 t1) 0).2
  have mV (i) := (slice_meas (ev₂.kernel.measurable s s0 s1) (y i)).1
  have mp := point_meas (ev.kernel.measurable h h0 h1) hB.measurable
  let F : (Ω₁ × Ω₂) × (Ker × Path) → ℝ := fun p => duo ψ φ (inner M) (outer M)
    (pathQ fun x => K₁ τ p.1.1 x 0) (fun i => pathQ (K₂ s p.1.2 (y i))) p.2.2 (out p.2.1 p.2.2)
  have mF : Measurable F := duo_comp T.cψ T.cφ (mU.comp (measurable_fst.comp measurable_fst))
    (fun i => (mV i).comp (measurable_snd.comp measurable_fst))
    (measurable_snd.comp measurable_snd) (act_comp (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd) _ _)
  have a : MeasurePreserving (fun z : (Ω₁ × Ω) × (Ω₂ × S) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((P₁.prod P).prod (P₂.prod Q)) ((P₁.prod P₂).prod (P.prod Q)) := by
    have b : MeasurePreserving (fun z : Ω × (Ω₂ × S) => (z.2.1, (z.1, z.2.2)))
        (P.prod (P₂.prod Q)) (P₂.prod (P.prod Q)) :=
      (measurePreserving_prodAssoc P₂ P Q).comp ((Measure.measurePreserving_swap.prod
        (MeasurePreserving.id Q)).comp
          ((measurePreserving_prodAssoc P P₂ Q).symm MeasurableEquiv.prodAssoc))
    exact ((measurePreserving_prodAssoc P₁ P₂ (P.prod Q)).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id P₁).prod b).comp (measurePreserving_prodAssoc P₁ P (P₂.prod Q)))
  have c : MeasurePreserving (Prod.map (id : Ω₁ × Ω₂ → Ω₁ × Ω₂) (point K B h))
      ((P₁.prod P₂).prod (P.prod Q)) ((P₁.prod P₂).prod ((kerAt P K h).prod (pathLaw Q B))) :=
    (MeasurePreserving.id _).prod ⟨mp, point_law (ev.kernel.measurable h h0 h1) hB.measurable⟩
  have d := c.comp a
  have iF : Integrable F ((P₁.prod P₂).prod ((kerAt P K h).prod (pathLaw Q B))) :=
    .of_bound mF.aestronglyMeasurable C (.of_forall fun p => T.bound _ _)
  have e := integral_map d.aemeasurable (f := F) mF.aestronglyMeasurable
  rw [d.map_eq, integral_prod _ iF] at e
  exact e.symm

end Means

/-- **L:goe-step** for two abstract kernels. -/
theorem stepFromLevel : StepFromLevelTarget := by
  intro Ω₁ Ω₂ S _ _ _ P₁ P₂ Q _ _ _ K₁ K₂ B hB hy lev ψ m φ x j ε hm hj ε0 ε1 hψ' cψ hφ' cφ
  obtain ⟨L, hψ⟩ := hψ'
  obtain ⟨L', hφ⟩ := hφ'
  obtain ⟨C, C0, I, b1, b2, b3⟩ := pairing_bounds hψ cψ hφ cφ
  have T : Tests ψ φ C := ⟨C0, hψ.continuous, hφ.continuous, b2, b3⟩
  let Y : ℝ := ∑ i, |(x i : ℝ)| + 1
  have Y0 : 0 ≤ Y := by positivity
  have hY (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) (i) : |(x i : ℝ) + δ| ≤ Y := by
    have := Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    exact (abs_add_le _ _).trans (add_le_add this (by rw [abs_of_nonneg hδ.1]; exact hδ.2))
  obtain ⟨D₁, t₁, d₁, p₁, W₁⟩ := window_order hB hy.first hy.first hy.second hy.confined
    hy.confinedReverse T Y0 132
  obtain ⟨D₂, t₂, d₂, p₂, W₂⟩ := window_order hB hy.first hy.second hy.second hy.confined
    hy.confinedReverse T Y0 132
  obtain ⟨D₃, t₃, d₃, p₃, SH⟩ := short_step hB hy lev T x hj
  let r : ℝ := min (1 / 2) (min t₁ (min t₂ t₃))
  have r0 : 0 < r := lt_min (by norm_num) (lt_min p₁ (lt_min p₂ p₃))
  let E : ℝ := D₁ + D₂ + D₃
  have E0 : 0 ≤ E := by positivity
  refine ⟨E, r ^ 120, by positivity, fun h s h0 hr hs hs' => ?_⟩
  obtain ⟨t, t0, rfl⟩ : ∃ t : ℝ, 0 < t ∧ h = t ^ 120 := ⟨h ^ (1 / 120 : ℝ), by positivity, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num⟩
  have tr : t ≤ r := le_of_pow_le_pow_left₀ (by norm_num) r0.le hr
  have ht : t ∈ Small := ⟨t0, tr.trans (min_le_left _ _)⟩
  have g₁ : t ≤ t₁ := tr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g₂ : t ≤ t₂ := tr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have g₃ : t ≤ t₃ := tr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have h1 : t ^ 120 ≤ 1 := pow_le_one₀ t0.le (small_le ht)
  set τ := 1 - s - t ^ 120 with hτ
  have τ0 : 0 < τ := by linarith
  have τ1 : τ ≤ 1 := by linarith
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 1 := by linarith
  have pj : IsProbabilityMeasure (shiftLaw j) := shift_prob hj
  obtain ⟨i₁, m₁, e₁⟩ := unfold_test hB hy.first hy.first hy.second τ0 τ1 h0 h1 s0 s1
    hψ.continuous hφ.continuous I b1 x hj
  obtain ⟨i₂, m₂, e₂⟩ := unfold_test hB hy.first hy.second hy.second τ0 τ1 h0 h1 s0 s1
    hψ.continuous hφ.continuous I b1 x hj
  refine ⟨i₁, i₂, ?_⟩
  rw [e₁, e₂]
  -- the shift lies in the unit interval
  have sh : ∀ᵐ δ ∂shiftLaw j, δ ∈ Icc (0 : ℝ) 1 := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with δ hδ
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨hδ.1, hδ.2.trans (by rw [div_le_one (by linarith)]; exact j1)⟩
  have mU := (slice_meas (hy.first.kernel.measurable τ τ0 τ1) 0).2
  have mV (i) : Measurable fun p : ℝ × Ω₂ => (pathQ (K₂ s p.2 (x i + p.1)) : Path) :=
    measurable_pi_iff.2 fun q => measurable_uncurry_of_continuous_of_measurable
      (u := fun (δ : ℝ) (ω : Ω₂) => K₂ s ω (x i + δ) q)
      (fun ω => (hy.second.kernel.continuous s s0 s1 ω).comp (by fun_prop :
        Continuous fun δ : ℝ => ((x i + δ, (q : ℝ)) : ℝ × ℝ)))
      fun δ => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
        (hy.second.kernel.measurable s s0 s1))
  let G (κ : Measure Ker) : Ω₁ × (ℝ × Ω₂) → ℝ := fun p => pairMean ψ φ κ (pathLaw Q B) t⁻¹
    (pathQ fun x => K₁ τ p.1 x 0) (fun i => pathQ (K₂ s p.2.2 (x i + p.2.1)))
  have mG (κ : Measure Ker) [IsProbabilityMeasure κ] : Measurable (G κ) :=
    pairMean_meas T κ _ _ (mU.comp measurable_fst) fun i => (mV i).comp measurable_snd
  have ρ : MeasurePreserving (fun p : ℝ × (Ω₁ × Ω₂) => (p.2.1, (p.1, p.2.2)))
      ((shiftLaw j).prod (P₁.prod P₂)) (P₁.prod ((shiftLaw j).prod P₂)) :=
    (measurePreserving_prodAssoc P₁ (shiftLaw j) P₂).comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id P₂)).comp ((measurePreserving_prodAssoc (shiftLaw j) P₁ P₂).symm
        MeasurableEquiv.prodAssoc))
  have iG (κ : Measure Ker) [IsProbabilityMeasure κ] :
      Integrable (G κ) (P₁.prod ((shiftLaw j).prod P₂)) :=
    .of_bound (mG κ).aestronglyMeasurable C (.of_forall fun p => pairMean_bound T _ _ _ _ _)
  have iG' (κ : Measure Ker) [IsProbabilityMeasure κ] : Integrable (fun p : ℝ × (Ω₁ × Ω₂) =>
      G κ (p.2.1, (p.1, p.2.2))) ((shiftLaw j).prod (P₁.prod P₂)) :=
    (ρ.integrable_comp (mG κ).aestronglyMeasurable).2 (iG κ)
  have swap (κ : Measure Ker) [IsProbabilityMeasure κ] :
      ∫ δ, ∫ p : Ω₁ × Ω₂, G κ (p.1, (δ, p.2)) ∂P₁.prod P₂ ∂shiftLaw j =
        ∫ ω, ∫ p : ℝ × Ω₂, G κ (ω, p) ∂(shiftLaw j).prod P₂ ∂P₁ := by
    rw [← integral_prod _ (iG κ), ← integral_prod (fun p : ℝ × (Ω₁ × Ω₂) =>
      G κ (p.2.1, (p.1, p.2.2))) (iG' κ), ← ρ.map_eq,
      integral_map ρ.aemeasurable (mG κ).aestronglyMeasurable]
  have T0 : 0 < t ^ 132 := by positivity
  -- one middle kernel
  have one₁ : |∫ δ, ∫ z : (Ω₁ × Ω₁) × (Ω₂ × S), pairing ψ φ (last (kerQ (K₁ τ z.1.1))
      (kerQ (K₁ (t ^ 120) z.1.2)) (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2)))
      (fun i => B z.2.2 (x i + δ)) ∂(P₁.prod P₁).prod (P₂.prod Q) ∂shiftLaw j -
      ∫ ω, ∫ p : ℝ × Ω₂, G (kerLaw P₁ K₁ t) (ω, p) ∂(shiftLaw j).prod P₂ ∂P₁| ≤ D₁ * t ^ 132 := by
    rw [← swap, ← integral_sub m₁ (iG' (kerLaw P₁ K₁ t)).integral_prod_left, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D₁ * t ^ 132) ?_).trans (by simp)
    filter_upwards [sh] with δ hδ
    have w := W₁ t ht g₁ τ (t ^ 120) s τ0 τ1 h0 h1 s0 s1 (fun i => x i + δ) (hY δ hδ)
    rw [mean_eq hB hy.first hy.first hy.second τ0 τ1 h0 h1 s0 s1 T] at w
    rw [reverse_turn hB hy.first hy.first hy.second hy.pair τ0 τ1 h0 h1 s0 s1 hψ.continuous
      hφ.continuous]
    exact w
  have one₂ : |∫ δ, ∫ z : (Ω₁ × Ω₂) × (Ω₂ × S), pairing ψ φ (last (kerQ (K₁ τ z.1.1))
      (kerQ (K₂ (t ^ 120) z.1.2)) (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2)))
      (fun i => B z.2.2 (x i + δ)) ∂(P₁.prod P₂).prod (P₂.prod Q) ∂shiftLaw j -
      ∫ ω, ∫ p : ℝ × Ω₂, G (kerLaw P₂ K₂ t) (ω, p) ∂(shiftLaw j).prod P₂ ∂P₁| ≤ D₂ * t ^ 132 := by
    rw [← swap, ← integral_sub m₂ (iG' (kerLaw P₂ K₂ t)).integral_prod_left, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D₂ * t ^ 132) ?_).trans (by simp)
    filter_upwards [sh] with δ hδ
    have w := W₂ t ht g₂ τ (t ^ 120) s τ0 τ1 h0 h1 s0 s1 (fun i => x i + δ) (hY δ hδ)
    rw [mean_eq hB hy.first hy.second hy.second τ0 τ1 h0 h1 s0 s1 T] at w
    rw [reverse_turn hB hy.first hy.second hy.second hy.pair τ0 τ1 h0 h1 s0 s1 hψ.continuous
      hφ.continuous]
    exact w
  -- the short step
  have mid : |∫ ω, ∫ p : ℝ × Ω₂, G (kerLaw P₁ K₁ t) (ω, p) ∂(shiftLaw j).prod P₂ ∂P₁ -
      ∫ ω, ∫ p : ℝ × Ω₂, G (kerLaw P₂ K₂ t) (ω, p) ∂(shiftLaw j).prod P₂ ∂P₁| ≤
      D₃ * t ^ 132 := by
    rw [← integral_sub (iG _).integral_prod_left (iG _).integral_prod_left, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D₃ * t ^ 132) (.of_forall fun ω => ?_)).trans
      (by simp)
    have j₁ (κ : Measure Ker) [IsProbabilityMeasure κ] :
        Integrable (fun p : ℝ × Ω₂ => G κ (ω, p)) ((shiftLaw j).prod P₂) :=
      .of_bound ((mG κ).comp measurable_prodMk_left).aestronglyMeasurable C
        (.of_forall fun p => pairMean_bound T _ _ _ _ _)
    obtain ⟨g, ig, vg, hg⟩ := SH t ht g₃ (K₂ s) (hy.second.kernel.measurable s s0 s1)
      (hy.second.kernel.continuous s s0 s1) (fun b => hy.second.kernel.translation s b s0 s1)
      (fun x => K₁ τ ω x 0) ((hy.first.kernel.continuous τ τ0 τ1 ω).comp
        (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))))
    rw [← integral_sub (j₁ _) (j₁ _)]
    refine (norm_integral_le_of_norm_le ig ?_).trans vg
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae sh] with p hp
    exact hg p.1 hp p.2
  have pw : (t ^ 120) ^ (11 / 10 : ℝ) = t ^ 132 := scale_rpow t0 132 _ (by norm_num)
  have lg : 1 ≤ (1 + |Real.log (t ^ 120)|) ^ E :=
    Real.one_le_rpow (by linarith [abs_nonneg (Real.log (t ^ 120))]) E0
  rw [pw]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) lg)
  have a1 := abs_le.1 one₁
  have a2 := abs_le.1 one₂
  have a3 := abs_le.1 mid
  have eE : E * t ^ 132 = D₁ * t ^ 132 + D₂ * t ^ 132 + D₃ * t ^ 132 := by simp only [E]; ring
  rw [eE, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **The comparison step**, both lemmas together. -/
theorem step : StepTarget := by
  intro Ω₁ Ω₂ S _ _ _ P₁ P₂ Q _ _ _ K₁ K₂ B hB hy
  exact stepFromLevel Ω₁ Ω₂ S P₁ P₂ Q K₁ K₂ B hB hy
    (relativeLevel Ω₁ Ω₂ S P₁ P₂ Q K₁ K₂ B hB hy.first hy.second 1 one_pos)

end TetrominoDeposition.Goe.Jump
