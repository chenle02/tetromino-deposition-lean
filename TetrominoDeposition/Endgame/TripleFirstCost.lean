/-
Le Chen. Subtracting the pinned value adds at most one more copy of the total loss. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstIntegrals
public import TetrominoDeposition.Endgame.TripleFirstWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {Ω : Type*} {data : LocalData Ω} {d : ℝ} {n : ℕ}

lemma cost_bound {w : Ω × Profile ℝ} (h : good (data.N w.1)) (d : ℝ) (n : ℕ) :
    |Offers.cost (Offers.window data.B d n) (Offers.cut data.B d n) (sample data n w)| ≤
      2 * total data d n w := by
  let I := Gaussian.radius (Offers.window data.B d n)
  let F := fun j => pinnedHeight data n w j -
    Offers.best (Offers.cut data.B d n) (rows data n w.1 j) w.2
  have hz : (0 : ℤ) ∈ I := Offers.zero_in _
  have hI : I.Nonempty := ⟨0, hz⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hI (fun i => |F (0 + i) - F 0|)
  change |I.sup' hI (fun i => |F (0 + i) - F 0|)| ≤ _
  have heq : F j - F 0 = gap data d n j w - gap data d n 0 w := by
    rw [gap_eq, gap_eq]
    unfold F pinnedHeight
    ring
  rw [he, abs_abs, zero_add, heq, two_mul]
  exact (abs_sub _ _).trans (add_le_add (gap_le_total h hj) (gap_le_total h hz))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Gaussian.Law} {θ : unitInterval} {C u : ℝ}

lemma cost_estimate (hc : MarkedClocks θ P data.N data.A)
    (hl : ∀ j : ℤ, Moment (P.prod μ) (lost data d n j) 1 C u) :
    let K := Offers.cost (Offers.window data.B d n) (Offers.cut data.B d n)
    let γ := (P.prod μ).map (sample data n)
    Integrable K γ ∧ (∫ z, K z ∂γ) ≤
      2 * (((Gaussian.radius (Offers.window data.B d n)).card : ℝ) * (C * u)) := by
  intro K γ
  have hm : Measurable K := cost_meas (Offers.window data.B d n) (Offers.cut data.B d n)
  have hs := sample_meas hc n
  obtain ⟨hi, he⟩ := total_estimate hl
  have hb : ∀ᵐ w ∂P.prod μ, |K (sample data n w)| ≤ 2 * total data d n w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Cell.search_event (Cell.cell_inputs hc).1)] with w h
    exact cost_bound h.1 d n
  have ht := hi.const_mul 2
  have hk : Integrable (K ∘ sample data n) (P.prod μ) := by
    refine ht.mono' (hm.comp hs).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hb
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).mpr hk, ?_⟩
  unfold γ
  rw [integral_map hs.aemeasurable hm.aestronglyMeasurable]
  refine (integral_mono_ae hk ht (hb.mono fun _ h => (le_abs_self _).trans h)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end TetrominoDeposition.Endgame.Triple.FirstInterval
