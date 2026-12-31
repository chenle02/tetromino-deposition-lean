/-
Le Chen. T:goe-flat by the short route: the law of a limit does not change when
both sites move by the same amount.
-/
module

public import TetrominoDeposition.Goe.GeoSites
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- Two random functions of two real variables have the same law if all their finite vectors of
values have. -/
lemma identDistrib_of_vectors {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ → ℝ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ I : Finset (ℝ × ℝ), P.map (fun ω (a : I) => X ω a.1.1 a.1.2) =
      P.map (fun ω (a : I) => Y ω a.1.1 a.1.2)) : IdentDistrib X Y P P := by
  have flat {X : Ω → ℝ → ℝ → ℝ} (hX : Measurable X) :
      Measurable fun ω (a : ℝ × ℝ) => X ω a.1 a.2 := Measurable.of_eval fun a =>
    (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp hX)
  have mc : Measurable fun (f : ℝ × ℝ → ℝ) (x y : ℝ) => f (x, y) :=
    Measurable.of_eval fun x => Measurable.of_eval fun y => measurable_pi_apply _
  have k := (map_eq_iff_forall_finset_map_restrict_eq
    (X := fun (a : ℝ × ℝ) ω => X ω a.1 a.2)
    (Y := fun (a : ℝ × ℝ) ω => Y ω a.1 a.2) (flat hX).aemeasurable (flat hY).aemeasurable).2 h
  exact (IdentDistrib.mk (flat hX).aemeasurable (flat hY).aemeasurable k).comp mc

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

lemma GeoLimit.translation_dyadic (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ}
    (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1) (b : ℝ) :
    IdentDistrib (fun ω x y => k h ω (x + b) (y + b)) (k h) P P := by
  have mk := H.measurable h h₀
  refine identDistrib_of_vectors (Measurable.of_eval fun x => Measurable.of_eval fun y =>
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp mk)) mk fun S => ?_
  let L (m : ℕ) : ℕ := levels h (φ m)
  let i (m : ℕ) (a : S) : ℤ := ⌊a.1.1 * unit (φ m)⌋
  let j (m : ℕ) (a : S) : ℤ := ⌊a.1.2 * unit (φ m) + L m / 3⌋
  let r (m : ℕ) : ℤ := ⌊b * unit (φ m)⌋
  have fl (t : ℝ) : |(⌊t⌋ : ℝ) - t| ≤ 1 := by
    rw [abs_sub_comm, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have v₁ := H.sites hw dy h₀ h₁ (x := fun a : S => a.1.1) (y := fun a : S => a.1.2) (i := i)
    (j := j) (fun a => site_tendsto H.mono (l := fun _ => 0) (C := 1) fun m => by
      simpa using fl (a.1.1 * unit (φ m)))
    (fun a => site_tendsto H.mono (l := fun m => (L m : ℤ)) (C := 1) fun m => by
      simpa using fl (a.1.2 * unit (φ m) + L m / 3))
  have two {s t : ℝ} : |((⌊s⌋ + ⌊t⌋ : ℤ) : ℝ) - (s + t)| ≤ 2 := by
    have := abs_add_le ((⌊s⌋ : ℝ) - s) ((⌊t⌋ : ℝ) - t)
    push_cast
    rw [show (⌊s⌋ : ℝ) + ⌊t⌋ - (s + t) = (⌊s⌋ - s) + (⌊t⌋ - t) by ring]
    linarith [fl s, fl t]
  have v₂ := H.sites hw dy h₀ h₁ (x := fun a : S => a.1.1 + b) (y := fun a : S => a.1.2 + b)
    (i := fun m a => i m a + r m) (j := fun m a => j m a + r m)
    (fun a => site_tendsto H.mono (l := fun _ => 0) (C := 2) fun m => by
      have := two (s := a.1.1 * unit (φ m)) (t := b * unit (φ m))
      rw [show (a.1.1 + b) * unit (φ m) + ((0 : ℤ) : ℝ) / 3 =
        a.1.1 * unit (φ m) + b * unit (φ m) by push_cast; ring]
      exact this)
    (fun a => site_tendsto H.mono (l := fun m => (L m : ℤ)) (C := 2) fun m => by
      have := two (s := a.1.2 * unit (φ m) + L m / 3) (t := b * unit (φ m))
      rw [show (a.1.2 + b) * unit (φ m) + ((L m : ℤ) : ℝ) / 3 =
        a.1.2 * unit (φ m) + L m / 3 + b * unit (φ m) by push_cast; ring]
      exact this)
  let V (m : ℕ) (w : Weights) (a : S) : ℝ := scaled (scale (φ m)) w (L m) (i m a) (j m a)
  have mV (m : ℕ) : Measurable (V m) := Measurable.of_eval fun a => scaled_measurable _ _ _ _
  have e (m : ℕ) (τ : T) : (fun a : S => scaled (scale (φ m)) (w τ) (L m) (i m a + r m)
      (j m a + r m)) = V m (shift (r m) 0 (w τ)) := by
    funext a
    simp only [V, scaled, centred_shift, add_zero]
  have eq (m : ℕ) : μ.map (fun τ (a : S) => scaled (scale (φ m)) (w τ) (L m) (i m a + r m)
      (j m a + r m)) = μ.map fun τ => V m (w τ) := by
    refine (congrArg (Measure.map · μ) (funext (e m))).trans ?_
    exact ((hw.shift_law (r m) 0).comp (mV m)).map_eq
  exact tendstoInDistribution_unique _ v₂ ⟨v₂.forall_aemeasurable, v₁.aemeasurable_limit,
    v₁.tendsto.congr fun m => Subtype.ext (eq m).symm⟩

/-- **T6a, translation.** -/
theorem limitTranslation : LimitTranslation := by
  intro T Ω _ _ μ _ w φ P _ k hw H h b h₀
  by_cases hd : IsDyadic h ∧ h ≤ 1
  · exact H.translation_dyadic hw hd.1 h₀ hd.2 b
  have one := H.translation_dyadic hw (h := 1) ⟨1, 0, by norm_num⟩ one_pos le_rfl
    (b / h ^ (2 / 3 : ℝ))
  let g : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun f x y =>
    h ^ (1 / 3 : ℝ) * f (x / h ^ (2 / 3 : ℝ)) (y / h ^ (2 / 3 : ℝ))
  have mg : Measurable g := Measurable.of_eval fun x => Measurable.of_eval fun y =>
    Measurable.const_mul (f := fun f : ℝ → ℝ → ℝ => f (x / h ^ (2 / 3 : ℝ)) (y / h ^ (2 / 3 : ℝ)))
      ((measurable_pi_apply (y / h ^ (2 / 3 : ℝ))).comp
        (measurable_pi_apply (x / h ^ (2 / 3 : ℝ)))) _
  have e₁ : (fun ω x y => k h ω (x + b) (y + b)) =
      g ∘ fun ω x y => k 1 ω (x + b / h ^ (2 / 3 : ℝ)) (y + b / h ^ (2 / 3 : ℝ)) := by
    funext ω x y
    simp only [H.filled h h₀ hd, add_div, g, comp_apply]
  have e₂ : k h = g ∘ k 1 := by
    funext ω x y
    exact H.filled h h₀ hd ω x y
  rw [e₁, e₂]
  exact one.comp mg

end Geo
end TetrominoDeposition.Goe
