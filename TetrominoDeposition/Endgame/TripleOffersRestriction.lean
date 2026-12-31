/-
Le Chen. Cost of replacing the pinned output by the restricted one. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersIntegrals

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

/-- The restricted spatial offer after subtracting the height at the origin. -/
def localized (k : ℕ) (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ)
    (w : Rows × Profile ℝ) : ℝ :=
  Gaussian.offered I hI f (fun j => best k (w.1 j) w.2) - best k (w.1 0) w.2

variable {m k : ℕ} {I : Finset ℤ} {ρ : Measure Rows} {σ τ : Gaussian.Law}

lemma localized_integrable [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m) (f : ℤ → ℝ)
    (h : ∀ j ∈ Gaussian.radius m,
      Integrable (fun w : Rows × Profile ℝ => best k (w.1 j) w.2) (ρ.prod σ)) :
    Integrable (localized k I hI f) (ρ.prod σ) := by
  have hi := finite_sup hI (fun j (w : Rows × Profile ℝ) => best k (w.1 j) w.2 + f j)
    (p := fun F => Integrable F (ρ.prod σ)) (fun _ ha _ hb => ha.sup hb)
    (fun j hj => (h j (hm hj)).add (integrable_const _))
  exact hi.sub (h 0 (zero_in m))

/-- The same oscillation bounds the error for every choice of the offsets. -/
lemma pin_error (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m) (f : ℤ → ℝ)
    (X Y : Profile ℝ) (hX : X 0 = 0) :
    |Gaussian.offered I hI f X - (Gaussian.offered I hI f Y - Y 0)| ≤
      Gaussian.oscillation m 0 (fun j => X j - Y j) := by
  have he (j : ℤ) (hj : j ∈ I) :
      |X j - Y j - (X 0 - Y 0)| ≤ Gaussian.oscillation m 0 (fun i => X i - Y i) := by
    simpa only [Gaussian.oscillation, zero_add] using
      (Finset.le_sup' (fun i => |X (0+i) - Y (0+i) - (X 0 - Y 0)|) (hm hj))
  unfold Gaussian.offered
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨j, hj, ht⟩ := Finset.exists_mem_eq_sup' hI (fun i => Y i + f i)
    rw [ht]
    linarith only [hX, (abs_le.mp (he j hj)).1, Finset.le_sup' (fun i => X i + f i) hj]
  · obtain ⟨j, hj, ht⟩ := Finset.exists_mem_eq_sup' hI (fun i => X i + f i)
    rw [ht]
    linarith only [hX, (abs_le.mp (he j hj)).2, Finset.le_sup' (fun i => Y i + f i) hj]

/-- Transfer integrability and the comparison along the two marginals of γ.
No product assumption between the actual and restricted outputs is used. -/
lemma transfer (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m) (f : ℤ → ℝ)
    (hτ : Pinned τ) (hi : Integrable (localized k I hI f) (ρ.prod σ))
    {γ : Measure ((Rows × Profile ℝ) × Profile ℝ)}
    (ha : γ.map Prod.fst = ρ.prod σ) (hb : γ.map Prod.snd = τ)
    (hc : Integrable (cost m k) γ) :
    Integrable (Gaussian.offered I hI f) τ ∧
    |(∫ X, Gaussian.offered I hI f X ∂τ) - (∫ w, localized k I hI f w ∂ρ.prod σ)| ≤
      ∫ w, cost m k w ∂γ := by
  rw [← ha] at hi ⊢
  rw [← hb] at hτ ⊢
  have hp : ∀ᵐ w ∂γ, w.2 0 = 0 := ae_of_ae_map measurable_snd.aemeasurable hτ
  have hg : Integrable (fun w => localized k I hI f w.1) γ :=
    (integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  have hf : Measurable (fun w : (Rows × Profile ℝ) × Profile ℝ =>
      Gaussian.offered I hI f w.2) := (measurable_offered hI f).comp measurable_snd
  have he : ∀ᵐ w ∂γ, |Gaussian.offered I hI f w.2 - localized k I hI f w.1| ≤ cost m k w := by
    filter_upwards [hp] with w hw
    exact pin_error hI hm f w.2 (fun j => best k (w.1.1 j) w.1.2) hw
  have hd : Integrable (fun w => Gaussian.offered I hI f w.2 - localized k I hI f w.1) γ :=
    hc.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using he)
  have ht : Integrable (fun w => Gaussian.offered I hI f w.2) γ := by
    exact (hd.add hg).congr (Eventually.of_forall fun w => sub_add_cancel _ _)
  refine ⟨(integrable_map_measure (measurable_offered hI f).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr ht, ?_⟩
  rw [integral_map measurable_snd.aemeasurable (measurable_offered hI f).aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable, ← integral_sub ht hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hd.abs hc he)

end Offers

end TetrominoDeposition.Endgame
