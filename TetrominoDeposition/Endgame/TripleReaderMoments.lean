/-
Le Chen. Control both losses with the full ceiling radius at horizon n. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderSamples
public import TetrominoDeposition.Endgame.TripleAssemblyIdentification

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

lemma smaller_moment {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ}
    {q C u : ℝ} (hq : 1 ≤ q) (hf : Measurable f) (hg : Moment μ g q C u)
    (hle : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : Moment μ f q C u := by
  have hp : ∀ᵐ x ∂μ, |f x| ^ q ≤ |g x| ^ q :=
    hle.mono fun _ h => Real.rpow_le_rpow (abs_nonneg _) h (by linarith)
  have hi : Integrable (fun x => |f x| ^ q) μ := by
    refine hg.2.1.mono' ((continuous_abs.measurable.comp hf).pow_const q).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] using hp
  exact ⟨hf.aemeasurable, hi, (integral_mono_ae hi hg.2.1 hp).trans hg.2.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {data : LocalData Ω} {g : ℕ → Counts × Marks → Offers.Row} {α : unitInterval}
  {ν : Gaussian.Law} {ε q L : ℝ}

/-- At fixed q and L use the same constant, threshold, horizon and radius. -/
lemma loss_moments (hg : ReadsPassage data.v g) (hc : MarkedClocks α P data.N data.A)
    (hp : Offers.Pinned ν) (he : 0 < ε) (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n)
    (hl : LocalBounds P data ν) (hq : 1 ≤ q) (hL : 0 < L) :
    let r := Doubling.radius data.B ε
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Moment (P.prod ν) (fun w => readMiddle (r n) (mid data g n w) .loss)
        q C ((n : ℝ) ^ (-L)) ∧
      Moment (P.prod ν) (fun w => readFresh (r n) (newSample data g n w) .loss)
        q C ((n : ℝ) ^ (-L)) := by
  intro r
  obtain ⟨C, hC, ht⟩ := hl.2.2 1 ε q L zero_lt_one he hq hL
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, ht] with n hb ht
  have hw : 0 < data.B n ^ 2 := pow_pos (zero_lt_one.trans_le hb) _
  let m : ℝ := r n / (data.B n ^ 2)
  have hm : 1 * (n : ℝ) ^ ε ≤ m := by
    rw [one_mul]
    exact (le_div_iff₀ hw).mpr (Nat.le_ceil _)
  have hr : m * data.width n = (r n : ℝ) := div_mul_cancel₀ _ hw.ne'
  have hn : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  have h₁ := (ht n hn 0 m hm .start).2
  have h₂ := (ht _ le_rfl 0 m hm .path).2
  rw [hr] at h₁ h₂
  have hj := costs_ae hg hc hp n (r n)
  constructor
  · refine smaller_moment hq ((measurable_readMiddle _).comp (mid_meas hg hc n)).eval h₂ ?_
    filter_upwards [hj] with w h
    rw [abs_of_nonneg h.2.1]
    exact h.2.2.trans (le_abs_self _)
  · refine smaller_moment hq ((measurable_readFresh _).comp (new_meas hg hc n)).eval h₁ ?_
    exact hj.mono fun _ h => (congrArg abs h.1).le

end TetrominoDeposition.Endgame.Triple.Incoming
