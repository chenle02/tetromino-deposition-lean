/-
Le Chen. The ages marked near the last one of a random set. Book, Chapter 15. A time s of the
set is marked when the set has no mass below s - R. With mass in place of a supremum, the
marks are jointly measurable as soon as the set is.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.LastAge

/-- Physical times s in S with no mass of S below s - R. -/
def marked (S : Set ℝ) (R : ℝ) : Set ℝ := {s | s ∈ S ∧ volume (S ∩ Iio (s - R)) = 0}

/-- If no time of S lies below s - R, then s is marked. -/
lemma mem_marked {S : Set ℝ} {R s : ℝ} (hs : s ∈ S) (h : ∀ u ∈ S, s - R ≤ u) :
    s ∈ marked S R := by
  refine ⟨hs, ?_⟩
  have : S ∩ Iio (s - R) = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact h u
  rw [this, measure_empty]

/-- The marked times have measure at most R. -/
lemma marked_volume {S : Set ℝ} {R : ℝ} :
    volume (marked S R) ≤ ENNReal.ofReal R := by
  rcases (marked S R).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · simp [he]
  let Z : Set ℝ := {u | volume (S ∩ Iio u) = 0}
  have hZ : (Z).Nonempty := ⟨s₀ - R, hs₀.2⟩
  by_cases hb : BddAbove Z
  · let m := sSup Z
    have hlow : volume (S ∩ Iio m) = 0 := by
      obtain ⟨u, -, hu, huZ⟩ := exists_seq_tendsto_sSup hZ hb
      have hsub : S ∩ Iio m ⊆ ⋃ k, S ∩ Iio (u k) := by
        rintro x ⟨hx, hxm⟩
        obtain ⟨k, hk⟩ := (hu.eventually (lt_mem_nhds hxm)).exists
        exact mem_iUnion.mpr ⟨k, hx, hk⟩
      exact measure_mono_null hsub (measure_iUnion_null fun k => huZ k)
    have hsub : marked S R ⊆ (S ∩ Iio m) ∪ Icc m (m + R) := by
      rintro s ⟨hs, h0⟩
      rcases lt_or_ge s m with h | h
      · exact Or.inl ⟨hs, h⟩
      · have : s - R ≤ m := le_csSup hb h0
        exact Or.inr ⟨h, by linarith⟩
    calc volume (marked S R) ≤ volume (S ∩ Iio m) + volume (Icc m (m + R)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal R := by rw [hlow, Real.volume_Icc]; simp
  · have h0 : volume S = 0 := by
      have hsub : S ⊆ ⋃ k : ℕ, S ∩ Iio (k:ℝ) := fun x hx => by
        obtain ⟨k, hk⟩ := exists_nat_gt x
        exact mem_iUnion.mpr ⟨k, hx, hk⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      obtain ⟨u, hu, hku⟩ := not_bddAbove_iff.mp hb k
      exact measure_mono_null (inter_subset_inter_right _ (Iio_subset_Iio hku.le)) hu
    rw [measure_mono_null (show marked S R ⊆ S from fun _ h => h.1) h0]
    exact bot_le

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The marks of a jointly measurable random set are jointly measurable. -/
lemma marked_meas {S : Set (Ω × ℝ)} (hS : MeasurableSet S) (R : ℝ) :
    MeasurableSet {p : Ω × ℝ | p.2 ∈ marked {s | (p.1, s) ∈ S} R} := by
  have hT : MeasurableSet {q : (Ω × ℝ) × ℝ | (q.1.1, q.2) ∈ S ∧ q.2 < q.1.2 - R} :=
    (hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (measurableSet_lt measurable_snd ((measurable_snd.comp measurable_fst).sub_const R))
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hT
  exact hS.inter (hm (measurableSet_singleton 0))

/-- The expected marked time is at most R times the mass of the event on which
the set can be nonempty. -/
lemma marked_time (P : Measure Ω) [SFinite P] {S : Set (Ω × ℝ)} (hS : MeasurableSet S)
    {R : ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hSE : ∀ p ∈ S, p.1 ∈ E) :
    ∫⁻ s, P {ω | s ∈ marked {u | (ω, u) ∈ S} R} ≤ ENNReal.ofReal R * P E := by
  have hM := marked_meas hS R
  have h1 := Measure.prod_apply_symm (μ := P) (ν := (volume : Measure ℝ)) hM
  have h2 := Measure.prod_apply (μ := P) (ν := (volume : Measure ℝ)) hM
  change _ = ∫⁻ s, P {ω | s ∈ marked {u | (ω, u) ∈ S} R} at h1
  rw [← h1, h2, ← setLIntegral_const, ← lintegral_indicator hE]
  refine lintegral_mono fun ω => ?_
  change volume (marked {u | (ω, u) ∈ S} R) ≤ _
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h]
    exact marked_volume
  · rw [indicator_of_notMem h]
    have : marked {u | (ω, u) ∈ S} R = ∅ := by
      ext u
      simp only [mem_empty_iff_false, iff_false]
      exact fun hu => h (hSE _ hu.1)
    simp [this]

end TetrominoDeposition.Cell.LastAge
