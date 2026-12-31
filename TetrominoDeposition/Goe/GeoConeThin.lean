/-
Le Chen. ConeModulus, third part: when the ratios on some slots are lowered, an event that is
increasing in these slots alone loses probability. The other slots are unchanged, so nothing
is asked of the event there; this is the difference to `pi_mono`.
-/
module

public import TetrominoDeposition.Goe.GeoTail.FirstSide
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

/-- The minimum of two independent geometric variables is geometric: the third output of the
corner move. -/
lemma min_law {a b : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) :
    ((geo a).prod (geo b)).map (fun p => min p.1 p.2) = geo (a * b) := by
  have s0 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have s1 : a * b < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  let r : Fin 3 → ℝ := ![a, b, a * b]
  have r0 (l : Fin 3) : 0 ≤ r l := by fin_cases l <;> simp [r, ha.1, hb.1, s0]
  have r1 (l : Fin 3) : r l < 1 := by fin_cases l <;> simp [r, ha.2, hb.2, s1]
  have pr (l : Fin 3) : IsProbabilityMeasure (geo (r l)) := geo_prob (r0 l) (r1 l)
  have t := turn_preserving (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (fun l => geo (r l)) (fun l => 1 - r l) r (fun l => by linarith [r1 l]) r0
    (fun l k => geo_singleton _ k) (by simp [r])
  have out := ((measurePreserving_eval (fun l => geo (r l)) 2).comp t).map_eq
  have ind : IndepFun (fun x : Fin 3 → ℕ => x 0) (fun x => x 1) (Measure.pi fun l => geo (r l)) :=
    (iIndepFun_pi (X := fun _ : Fin 3 => (id : ℕ → ℕ)) fun _ => aemeasurable_id).indepFun
      (by decide)
  have pair := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable).1 ind
  rw [(measurePreserving_eval (fun l => geo (r l)) 0).map_eq,
    (measurePreserving_eval (fun l => geo (r l)) 1).map_eq] at pair
  change _ = (geo a).prod (geo b) at pair
  have mm : Measurable fun x : Fin 3 → ℕ => (x 0, x 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [← pair]
  exact (Measure.map_map (measurable_of_countable _) mm).trans out

/-- **Thinning.** The ratios on the set B of slots are lowered by the factor s. -/
theorem thin {ι : Type*} [Fintype ι] (B : ι → Prop) [DecidablePred B] {r r' : ι → ℝ} {s : ℝ}
    (hs : 0 ≤ s ∧ s < 1) (hr : ∀ l, 0 ≤ r' l ∧ r' l < 1) (on : ∀ l, B l → r l = r' l * s)
    (off : ∀ l, ¬ B l → r l = r' l) (A : Set (ι → ℕ))
    (mono : ∀ x x' : ι → ℕ, (∀ l, x l ≤ x' l) → (∀ l, ¬ B l → x l = x' l) → x ∈ A → x' ∈ A) :
    Measure.pi (fun l => geo (r l)) A ≤ Measure.pi (fun l => geo (r' l)) A := by
  have ps : IsProbabilityMeasure (geo s) := geo_prob hs.1 hs.2
  have pr (l : ι) : IsProbabilityMeasure (geo (r' l)) := geo_prob (hr l).1 (hr l).2
  let f (l : ι) (p : ℕ × ℕ) : ℕ := if B l then min p.1 p.2 else p.1
  have mf (l : ι) : Measurable (f l) := measurable_of_countable _
  have e₁ (l : ι) : ((geo (r' l)).prod (geo s)).map (f l) = geo (r l) := by
    by_cases h : B l
    · simp only [f, h, ite_true, on l h]
      exact min_law (hr l) hs
    · simp only [f, h, ite_false, off l h]
      exact measurePreserving_fst.map_eq
  have e₂ (l : ι) : ((geo (r' l)).prod (geo s)).map Prod.fst = geo (r' l) :=
    measurePreserving_fst.map_eq
  have sf (l : ι) : SigmaFinite (((geo (r' l)).prod (geo s)).map Prod.fst) := by
    rw [e₂]; infer_instance
  have mA : MeasurableSet A := A.to_countable.measurableSet
  have h₁ := Measure.pi_map_pi (μ := fun l => (geo (r' l)).prod (geo s)) (f := f)
    fun l => (mf l).aemeasurable
  have h₂ := Measure.pi_map_pi (μ := fun l => (geo (r' l)).prod (geo s))
    (f := fun (_ : ι) => Prod.fst) fun l => measurable_fst.aemeasurable
  simp only [e₁] at h₁
  simp only [e₂] at h₂
  have m₁ : Measurable fun (z : ι → ℕ × ℕ) l => f l (z l) :=
    Measurable.of_eval fun l => (mf l).comp (measurable_pi_apply l)
  have m₂ : Measurable fun (z : ι → ℕ × ℕ) l => (z l).1 :=
    Measurable.of_eval fun l => measurable_fst.comp (measurable_pi_apply l)
  rw [← h₁, ← h₂, Measure.map_apply m₁ mA, Measure.map_apply m₂ mA]
  refine measure_mono fun z hz => mono _ _ (fun l => ?_) (fun l h => ?_) hz
  · simp only [f]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  · simp only [f, h, ite_false]

end TetrominoDeposition.Goe.GeoTail
