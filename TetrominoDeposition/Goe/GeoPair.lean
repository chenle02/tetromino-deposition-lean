/-
Le Chen. T:goe-flat by the short route: the two halves of a path use disjoint
levels, so they may be read on two independent copies of the weights.
-/
module

public import TetrominoDeposition.Goe.GeoStripLimit

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The passage reads the levels it crosses -/

lemma passage_congr {w w' : Weights} {l : ℤ} (i : ℤ) (L : ℕ) (j : ℤ)
    (h : ∀ a n : ℤ, l < n → n ≤ l + L → w (a, n) = w' (a, n)) :
    passage w i l L j = passage w' i l L j := by
  induction L generalizing j with
  | zero => rfl
  | succ L ih =>
    have ih := fun j => ih j fun a n h₁ h₂ => h a n h₁ (by push_cast; linarith)
    simp only [passage, ih, h j (l + L + 1) (by omega) (by push_cast; linarith)]

/-- The weights u up to the level L, and above it the weights v moved by (t, L). -/
def stack (t : ℤ) (L : ℕ) (u v : Weights) : Weights := fun a =>
  if a.2 ≤ L then u a else shift (-t) (-L) v a

lemma centred_lower (t : ℤ) (L : ℕ) (u v : Weights) (i j : ℤ) :
    centred (stack t L u v) i 0 L j = centred u i 0 L j := by
  unfold centred
  rw [passage_congr (w' := u) i L j fun a n _ h => ite_eq_left (by simpa using h)]

lemma centred_upper (t : ℤ) (L M : ℕ) (u v : Weights) (r j : ℤ) :
    centred (stack t L u v) (r + t) L M j = centred v r 0 M (j - t) := by
  have h := centred_shift t L (stack t L u v) r 0 M (j - t)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  unfold centred
  rw [passage_congr (w' := v) r M (j - t) fun a n h₁ _ => ?_]
  have : ¬ n + (L : ℤ) ≤ L := by omega
  simp [shift, stack, this]

/-- The passage through both halves, in the units of the scale n. -/
lemma stack_scaled (hC : PassageComposition) {n L M : ℕ} {t : ℤ} (u v : Weights)
    {i j : ℤ} (hr : Reach i (L + M) j) :
    (∀ r, Reach i L (r + t) → Reach r M (j - t) →
      scaled n u L i (r + t) + scaled n v M r (j - t) ≤ scaled n (stack t L u v) (L + M) i j) ∧
    ∃ r, Reach i L (r + t) ∧ Reach r M (j - t) ∧
      scaled n (stack t L u v) (L + M) i j =
        scaled n u L i (r + t) + scaled n v M r (j - t) := by
  have hr₂ : j ≤ i + (L + M) := by have := hr.2; push_cast at this; exact this
  obtain ⟨⟨q, ⟨q₁, q₂, q₃, q₄⟩, hq⟩, up⟩ := hC (stack t L u v) i 0 j L M hr.1 hr₂
  have p₀ : (0 : ℝ) ≤ sigma * (n : ℝ) ^ (1 / 3 : ℝ) := mul_nonneg sigma_pos.le (by positivity)
  constructor
  · intro r r₁ r₂
    have k := up ⟨r + t, ⟨r₁.1, r₁.2, by linarith [r₂.1], by linarith [r₂.2]⟩, rfl⟩
    simp only [zero_add] at k
    rw [centred_lower, centred_upper] at k
    unfold scaled
    rw [← add_div]
    exact div_le_div_of_nonneg_right k p₀
  · refine ⟨q - t, ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · rw [sub_add_cancel]; exact ⟨q₁, q₂⟩
    · simp only [zero_add] at hq
      have e := centred_upper t L M u v (q - t) j
      rw [sub_add_cancel] at e
      rw [centred_lower, e] at hq
      unfold scaled
      rw [← add_div, sub_add_cancel, hq]

/-! ### The weights of the two halves are fair -/

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights}

lemma FairWeights.pairs {w' : T → Weights} (hw : FairWeights μ w) (hw' : FairWeights μ w') :
    iIndepFun (fun (a : ℤ × ℤ) (p : T × T) => (w p.1 a, w' p.2 a)) (μ.prod μ) := by
  have m₁ (a : ℤ × ℤ) : Measurable fun τ => w τ a := (measurable_pi_apply a).comp hw.measurable
  have m₂ (a : ℤ × ℤ) : Measurable fun τ => w' τ a := (measurable_pi_apply a).comp hw'.measurable
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun a =>
    ((m₁ a).comp measurable_fst).prodMk ((m₂ a).comp measurable_snd)).2 ?_
  have one (a : ℤ × ℤ) : (μ.prod μ).map (fun p : T × T => (w p.1 a, w' p.2 a)) =
      (geometricMeasure half).prod (geometricMeasure half) := by
    have := Measure.map_prod_map μ μ (m₁ a) (m₂ a)
    rw [(hw.law a).map_eq, (hw'.law a).map_eq] at this
    exact this.symm
  change _ = Measure.infinitePi fun a : ℤ × ℤ =>
    (μ.prod μ).map (fun p : T × T => (w p.1 a, w' p.2 a))
  rw [show (fun a : ℤ × ℤ => (μ.prod μ).map (fun p : T × T => (w p.1 a, w' p.2 a))) =
    fun _ => (geometricMeasure half).prod (geometricMeasure half) from funext one]
  rw [← Measure.infinitePi_prod_infinitePi,
    show (Measure.infinitePi fun _ : ℤ × ℤ => geometricMeasure half).prod
      (Measure.infinitePi fun _ : ℤ × ℤ => geometricMeasure half) = (μ.map w).prod (μ.map w') by
      rw [hw.map_eq, hw'.map_eq],
    Measure.map_prod_map _ _ hw.measurable hw'.measurable,
    Measure.map_map (by fun_prop) (hw.measurable.prodMap hw'.measurable)]
  rfl

lemma FairWeights.stacked (hw : FairWeights μ w) (t : ℤ) (L : ℕ) :
    FairWeights (μ.prod μ) fun p : T × T => stack t L (w p.1) (w p.2) := by
  have hv := hw.shifted (-t) (-L)
  have hi := (hw.pairs hv).comp (fun a : ℤ × ℤ => if a.2 ≤ (L : ℤ) then Prod.fst else Prod.snd)
    fun _ => measurable_of_countable _
  have e : (fun (a : ℤ × ℤ) (p : T × T) => stack t L (w p.1) (w p.2) a) =
      fun a => (if a.2 ≤ (L : ℤ) then Prod.fst else Prod.snd) ∘
        fun p : T × T => (w p.1 a, shift (-t) (-L) (w p.2) a) := by
    funext a p
    by_cases h : a.2 ≤ (L : ℤ) <;> simp [stack, h]
  have law (a : ℤ × ℤ) : HasLaw (fun p : T × T => stack t L (w p.1) (w p.2) a)
      (geometricMeasure half) (μ.prod μ) := by
    by_cases h : a.2 ≤ (L : ℤ)
    · simp only [stack, h, ite_true]
      exact (hw.law a).comp ⟨measurable_fst.aemeasurable, by simp⟩
    · simp only [stack, h, ite_false]
      exact (hv.law a).comp ⟨measurable_snd.aemeasurable, by simp⟩
  refine ⟨Measurable.of_eval fun a => ?_, law, by rw [e]; exact hi⟩
  by_cases h : a.2 ≤ (L : ℤ)
  · simp only [stack, h, ite_true]
    exact (measurable_pi_apply a).comp (hw.measurable.comp measurable_fst)
  · simp only [stack, h, ite_false]
    exact (measurable_pi_apply a).comp (hv.measurable.comp measurable_snd)

end Geo
end TetrominoDeposition.Goe
