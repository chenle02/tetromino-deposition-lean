/-
Le Chen. Comparison for every pattern of fixed groups and independent proposals. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.SlotMean
public import TetrominoDeposition.Ring.EmitMono

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {M L : ℕ} [NeZero M] [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {θ η : unitInterval}

lemma slot_swap (θ : unitInterval) (μ : Measure Mark) [IsProbabilityMeasure μ]
    {Z : Ω → ℕ → Slot M} (hm : Measurable Z) (A : Set (ZMod M)) (p : Program M)
    (F : List (Letter M) → ℝ) (hb : ∀ w, 0 ≤ F w ∧ F w ≤ 1) :
    (∫ a, ∫ ω, F (emit A a ++ fill A p (Z ω)) ∂P ∂slotLaw M θ μ) =
      ∫ ω, ∫ a, F (emit A a ++ fill A p (Z ω)) ∂slotLaw M θ μ ∂P := by
  refine integral_integral_swap (range_integrable ?_ (fun _ => hb _))
  exact measurable_from_prod_countable_right fun a =>
    (fill_meas A p (fun w => F (emit A a ++ w))).comp hm

lemma program_mono (hθη : θ ≤ η) {A : Set (ZMod (2*L))}
    (hA : ∀ i, twin i ∈ A ↔ i ∈ A)
    (hf : ∀ a, μ {a} ≠ 0 → 5 ≤ L ∨ (3 ≤ L ∧ isCell a))
    (hp : PairInsertion) (v : Option Visit) (f g : Surface (2*L)) (s : ℝ)
    (p : Program (2*L)) (u : List (Letter (2*L)))
    {Z : Ω → ℕ → Slot (2*L)} {Y : Ω' → ℕ → Slot (2*L)}
    (hx : IID P (slotLaw (2*L) θ μ) Z) (hy : IID Q (slotLaw (2*L) η μ) Y) :
    (∫ ω, prize v f g s (u ++ fill A p (Z ω)) ∂P) ≤
      ∫ ω, prize v f g s (u ++ fill A p (Y ω)) ∂Q := by
  induction p generalizing u Z Y with
  | nil => simp [fill]
  | cons a p ih =>
    cases a with
    | some w => simpa only [fill,List.append_assoc] using ih (u ++ w) hx hy
    | none =>
      let F := fun w => prize v f g s (u ++ w)
      have hb (w) : 0 ≤ F w ∧ F w ≤ 1 := prize_bounds _ _ _ _ _
      rw [slot_mean hx A p F hb,slot_mean hy A p F hb]
      refine le_trans ?_ (integral_mono (μ := slotLaw (2*L) η μ)
        (f := fun a => ∫ ω, F (emit A a ++ fill A p ((later 1 ∘ Z) ω)) ∂P)
        Integrable.of_finite Integrable.of_finite (fun a => ?_))
      · have h (q : unitInterval) := slot_swap (P := P) q μ (hx.later 1).1 A p F hb
        rw [h θ,h η]
        have hi (q : unitInterval) : Integrable
            (fun ω => ∫ a, F (emit A a ++ fill A p ((later 1 ∘ Z) ω)) ∂slotLaw (2*L) q μ) P :=
          (show Integrable (fun r : Slot (2*L) × Ω =>
            F (emit A r.1 ++ fill A p ((later 1 ∘ Z) r.2))) ((slotLaw (2*L) q μ).prod P) from
              range_integrable (measurable_from_prod_countable_right fun a =>
                (fill_meas A p (fun w => F (emit A a ++ w))).comp (hx.later 1).1)
                (fun _ => hb _)).integral_prod_right
        refine integral_mono (hi θ) (hi η) fun ω => ?_
        simpa only [F,List.append_assoc] using
          emit_mono hθη hA hf hp v f g s u (fill A p ((later 1 ∘ Z) ω))
      · simpa only [F,List.append_assoc] using
          ih (u ++ emit A a) (hx.later 1) (hy.later 1)

end TetrominoDeposition.Ring
