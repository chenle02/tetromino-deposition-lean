/-
Le Chen. Step 1 of the physical stationary bridge: one sticky diagram. Book, Chapter 15
(P:fixed-stationary). Statement: Cell/StationaryPhysicalTarget.lean.
-/
module

public import TetrominoDeposition.Cell.StationaryPhysicalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

namespace StationaryPhysicalProof

/-- A law transported along a measurable equivalence: if `F ∘ Φ = g ∘ F'`,
the law of `F'` pushed by `g` is the law of `F` under the pushed measure. -/
lemma hasLaw_conj {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (Φ : α ≃ᵐ β) {g : γ → δ} (hg : Measurable g)
    {μ : Measure α} {ρ : Measure γ} {F' : α → γ} {F : β → δ} (h : HasLaw F' ρ μ)
    (hF : ∀ a, F (Φ a) = g (F' a)) : HasLaw F (ρ.map g) (μ.map Φ) := by
  have hc : F ∘ Φ = g ∘ F' := funext hF
  have hm : AEMeasurable F (μ.map Φ) := by
    rw [Φ.measurableEmbedding.aemeasurable_map_iff, hc]
    exact hg.comp_aemeasurable h.aemeasurable
  refine ⟨hm, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm Φ.measurable.aemeasurable, hc,
    ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.aemeasurable, h.map_eq]

variable {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω)

lemma d_pos : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma d_mul_d : X.d * X.d = (X.α : ℝ) := Real.mul_self_sqrt X.α.2.1

/-- Division by `d` as a measurable equivalence of profiles. -/
def scale : Profile ℝ ≃ᵐ Profile ℝ where
  toFun Y i := Y i / X.d
  invFun Y i := Y i * X.d
  left_inv Y := by funext i; simp [(d_pos X).ne']
  right_inv Y := by funext i; simp [(d_pos X).ne']
  measurable_toFun := Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  measurable_invFun := Measurable.of_eval fun i => (measurable_pi_apply i).mul_const _

lemma scale_apply (Y : Profile ℝ) (i : ℤ) : scale X Y i = Y i / X.d := rfl

lemma law_eq (ν : Measure (Profile ℝ)) : physicalLaw X ν = ν.map (scale X) := rfl

/-- Clocks first, physical profile second. -/
def pair : Profile ℝ × Ω ≃ᵐ Ω × Profile ℝ :=
  (MeasurableEquiv.prodCongr (scale X) (MeasurableEquiv.refl Ω)).trans
    MeasurableEquiv.prodComm

lemma pair_apply (z : Profile ℝ × Ω) : pair X z = (z.2, scale X z.1) := rfl

lemma pair_map (ν : Measure (Profile ℝ)) [IsProbabilityMeasure ν] :
    (ν.prod X.law).map (pair X) = X.law.prod (physicalLaw X ν) := by
  have h1 : (pair X : Profile ℝ × Ω → Ω × Profile ℝ) =
      Prod.swap ∘ Prod.map (scale X) id := rfl
  rw [h1, ← Measure.map_map measurable_swap ((scale X).measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ (scale X).measurable measurable_id, Measure.map_id,
    Measure.prod_swap, law_eq]

/-- Sticky time `α t` is physical time `t`. -/
lemma physical_mul (t : Time) : X.physical ((X.α : ℝ) * t) = t := by
  unfold Ages.Diagram.physical
  rw [mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma evolve_eq (t : Time) (Y : Profile ℝ) (ω : Ω) (i : ℤ) :
    X.evolve ((X.α : ℝ) * t) Y ω i =
      X.d * height (X.N ω) (X.B ω) t i (scale X Y) - X.drift * ((X.α : ℝ) * t) := by
  unfold Ages.Diagram.evolve
  rw [physical_mul]
  rfl

lemma repin_height (t : Time) (Y : Profile ℝ) (ω : Ω) :
    Ages.repin (fun i => height (X.N ω) (X.B ω) t i (scale X Y)) =
      scale X (Ages.repin (X.evolve ((X.α : ℝ) * t) Y ω)) := by
  funext i
  simp only [Ages.repin, scale_apply, evolve_eq]
  field_simp [(d_pos X).ne']
  ring

lemma repin_shift (i : ℤ) (Y : Profile ℝ) :
    Ages.repin (shift i (scale X Y)) = scale X (Ages.repin (shift i Y)) := by
  funext j
  simp only [Ages.repin, shift, scale_apply]
  ring

lemma gain_eq (t : Time) (i : ℤ) (z : Profile ℝ × Ω) :
    height (X.N z.2) (X.B z.2) t i (scale X z.1) - scale X z.1 i =
      (X.current ((X.α : ℝ) * t) i z + (X.α : ℝ) * t * (X.speed 0 + X.drift)) / X.d := by
  have h := evolve_eq X t z.1 z.2 i
  simp only [Ages.Diagram.current, scale_apply, h]
  field_simp [(d_pos X).ne']
  ring

lemma speed_add_drift : X.speed 0 + X.drift = physicalSpeed X / X.d := by
  simp [Ages.Diagram.speed, physicalSpeed]

theorem stationaryPhysical {ν : Measure (Profile ℝ)} (hf : X.FlatLimit ν)
    (hi : X.Invariant ν) : StationaryPhysical X ν := by
  have : IsProbabilityMeasure ν := hf.1
  have hσ : IsProbabilityMeasure (physicalLaw X ν) := by
    rw [law_eq]; infer_instance
  refine ⟨hσ, ?_, ?_, ?_, ?_⟩
  · -- S1, pinning
    rw [law_eq, (scale X).measurableEmbedding.ae_map_iff]
    exact hf.2.1.mono fun Y h => by simp [scale_apply, h]
  · -- S2, shift
    intro i
    rw [law_eq]
    exact hasLaw_conj (scale X) (scale X).measurable (hi.1 i).2.2 (repin_shift X i)
  · -- S3, coordinate mean
    intro i
    rw [law_eq]
    refine ⟨?_, ?_⟩
    · rw [integrable_map_equiv (scale X) (fun Y => Y i)]
      exact (hi.1 i).1.div_const _
    · rw [integral_map_equiv (scale X) (fun Y => Y i)]
      simp only [scale_apply, integral_div, (hi.1 i).2.1, zero_div]
  · intro t
    have hl := (hi.2 ((X.α : ℝ) * t) (mul_nonneg X.α.2.1 t.2)).1
    have hc := (hi.2 ((X.α : ℝ) * t) (mul_nonneg X.α.2.1 t.2)).2
    rw [← pair_map X ν]
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · -- S5, repinned height law
      rw [law_eq]
      exact hasLaw_conj (pair X) (scale X).measurable hl fun z => repin_height X t z.1 z.2
    · -- S6, gain integrability
      rw [integrable_map_equiv (pair X)]
      have : (fun p : Ω × Profile ℝ => height (X.N p.1) (X.B p.1) t i p.2 - p.2 i) ∘ pair X =
          fun z => (X.current ((X.α : ℝ) * t) i z +
            (X.α : ℝ) * t * (X.speed 0 + X.drift)) / X.d := funext (gain_eq X t i)
      rw [this]
      exact ((hc i).1.add (integrable_const _)).div_const _
    · -- S6, mean current
      rw [integral_map_equiv (pair X)]
      simp only [pair_apply, gain_eq, integral_div]
      rw [integral_add (hc i).1 (integrable_const _), (hc i).2, integral_const, zero_add,
        speed_add_drift]
      simp only [probReal_univ, smul_eq_mul]
      have hd := (d_pos X).ne'
      field_simp
      rw [sq, d_mul_d]
      ring

theorem supply : StationaryPhysicalSupply.{u} := fun X _ hf hi => stationaryPhysical X hf hi

end StationaryPhysicalProof

end TetrominoDeposition.Cell
