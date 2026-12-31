/-
Le Chen. A single exceptional event for all lists from one starting bin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinChernoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Diameter

universe u

private lemma bin_union {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Countable ι] (E : ι → Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s : Finset ι, ∑ j ∈ s, μ.real (E j) ≤ c) :
    μ.real (⋃ j, E j) ≤ c := by
  have h : (∑' j, μ (E j)) ≤ ENNReal.ofReal c := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
    have hh := ENNReal.ofReal_le_ofReal (hs s)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hh
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_iUnion_le E).trans h)).trans_eq (ENNReal.toReal_ofReal hc)

lemma bin_lists {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (m : ℕ) (i : ℤ) (Z : ℕ → ℤ → Ω → ℝ),
      (∀ j < m, ∀ b : ℤ, Integrable (fun ω => Real.exp (τ*Z j b ω)) μ ∧
        (∫ ω, Real.exp (τ*Z j b ω) ∂μ) ≤ C) →
      (∀ b : ℕ → ℤ, iIndepFun (fun j : Fin m => Z j (b j)) μ) →
      μ.real {ω | ∃ b : ℕ → ℤ, b 0 = i ∧
        K*m + (1/8)*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| <
        ∑ j ∈ Finset.range m, Z j (b j) ω} ≤ Real.exp (-(m:ℝ)) := by
  obtain ⟨K,hK,hw⟩ := bin_weight hτ hC
  refine ⟨K,hK,?_⟩
  intro Ω _ μ _ m i Z hm hi
  let p (d : Fin m → ℤ) (n : ℕ) := i + ∑ j ∈ Finset.range n, if h : j < m then d ⟨j,h⟩ else 0
  let E (d : Fin m → ℤ) := {ω | K*m + (1/8)*∑ j, |(d j:ℝ)| <
    ∑ j : Fin m, Z j (p d j) ω}
  have hb (d : Fin m → ℤ) : μ.real (E d) ≤ ∏ j, binWeight τ C K (d j) :=
    bin_chernoff hτ d (hi (p d)) (fun j => hm j j.isLt _)
  refine (measureReal_mono ?_).trans (bin_union E (Real.exp_pos _).le
    (fun s => (Finset.sum_le_sum (fun d _ => hb d)).trans (hw m s)))
  rintro ω ⟨b,hb₀,h⟩
  let d (j : Fin m) := b (j.val+1) - b j
  have hp (j : Fin m) : p d j = b j := by
    unfold p
    have hs := Finset.sum_congr (s₁ := Finset.range j.val) rfl
      (f := fun k => if h : k < m then d ⟨k,h⟩ else 0)
      (g := fun k => b (k+1)-b k) (fun k hk => dite_eq_left ((Finset.mem_range.mp hk).trans j.isLt))
    rw [hs,Finset.sum_range_sub,hb₀,add_sub_cancel]
  refine mem_iUnion.mpr ⟨d,?_⟩
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  simpa only [E,mem_ofPred_eq,d,Int.cast_sub,hp] using h

end TetrominoDeposition.Shells.Diameter
