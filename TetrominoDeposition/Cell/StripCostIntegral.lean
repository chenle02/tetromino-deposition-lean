/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostChild

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A S C π : ℝ} {p n K : ℕ} {U F : Set Ω} {E : ℤ → Set Ω}
  {D : Fin n → ℤ → Ω → ℝ} {i : Fin n}

omit [IsProbabilityMeasure P] in
lemma cost_integrable {G : Set Ω} {d : Ω → ℝ}
    (hg : NullMeasurableSet G P) (hf : NullMeasurableSet F P)
    (hd : Integrable d P) : Integrable (cost G F d) P := by
  have he : cost G F d = G.indicator (F.indicator fun ω => |d ω|) := by
    ext ω
    by_cases h : ω ∈ F <;> by_cases h' : ω ∈ G <;> simp [cost,tick,h,h']
  rw [he]
  exact (hd.abs.indicator₀ hf).indicator₀ hg

omit [IsProbabilityMeasure P] in
lemma on_event {G : Set Ω} {f : Ω → ℝ}
    (hg : NullMeasurableSet G P) (hi : IntegrableOn f G P) :
    Means P (G.indicator f) (∫ ω in G, f ω ∂P) :=
  ⟨hi.integrable_indicator₀ hg,integral_indicator₀ hg⟩

lemma integrate (ha : 1 ≤ A) (hs : 0 < S)
    (hu : NullMeasurableSet U P) (hf : NullMeasurableSet F P)
    (hd : ∀ k ∈ shifts K, NullMeasurableSet (E k) P ∧ Integrable (D i k) P) :
    let B := A^2*S
    let H := U ∩ F ∩ stripHit K E (stripMark D A S i)
    let e := fun w => ∑ k ∈ shifts K, D i k w ^ 2
    let v := fun ω => ∑ k ∈ shifts K, cost (E k) F (D i k) ω
    NullMeasurableSet H P → IntegrableOn (fun w => e w ^ 2) F P →
    A^16*B^3 * (∫ ω in U, v ω ∂P) ≤
      B^4 * (∑ k ∈ shifts K, P.real (U ∩ F ∩ E k)) +
        A^64*B^4*P.real H + ∫ ω in F, e ω ^ 2 ∂P := by
  intro B H e v hh he
  have hi : Integrable v P := integrable_finsetSum (shifts K)
    fun k hk => cost_integrable (hd k hk).1 hf (hd k hk).2
  have hl := (on_event hu hi.integrableOn).scale (A^16*B^3)
  have hv := Means.sum (shifts K) fun k hk => Means.event ((hu.inter hf).inter (hd k hk).1)
  have hr := ((hv.scale (B^4)).add ((Means.event hh).scale (A^64*B^4))).add (on_event hf he)
  apply hl.bound hr
  filter_upwards with ω
  by_cases hw : ω ∈ U
  · rw [indicator_of_mem hw]
    exact child ha hs K E D i U F ω hw
  · rw [indicator_of_notMem hw, mul_zero]
    unfold tick
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg
      (fun k _ => indicator_nonneg (fun _ _ => zero_le_one) ω)))
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) ω)))
      (indicator_nonneg (fun _ _ => sq_nonneg _) ω)

end StripCost

end TetrominoDeposition.Cell
