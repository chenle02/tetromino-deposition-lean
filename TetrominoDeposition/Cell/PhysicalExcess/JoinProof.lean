/-
Le Chen. The overrun after concatenating independent tilted scores. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.PhysicalExcess.JoinExcess
public import TetrominoDeposition.Cell.MultipleMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

private lemma normalized_sum {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    {m : ℕ} (hn : 1 ≤ m) (v : ℝ) (A : Fin m → ℝ) {x : ℝ} (ha : ∑ i, A i ≤ x) :
    (m : ℝ)⁻¹ * (∑ i, (A i - s * v) / (s * k)) ≤
      (x - (m : ℝ) * s * v) / ((m : ℝ) * s * k) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hn)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_eq_div, div_div, ← mul_assoc _ s v,
    mul_comm (s * k), ← mul_assoc]
  exact div_le_div_of_nonneg_right (sub_le_sub ha le_rfl) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- Concatenating m short optimal paths gives a lower bound by a sample
average. Only the difference of the means and its sampling error are lost. -/
lemma joined_overrun (hm : MarkedClocks α P N M) {v₀ h k C : ℝ} {s t : Time} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hk : 0 < k) (hn : 1 ≤ m)
    (ht : (t : ℝ) = (m : ℝ) * (s : ℝ)) (hC : 0 < C)
    (hi : MemLp (scaled N M v₀ h k s 0) 2 P)
    (h2 : (∫ ω, (scaled N M v₀ h k s 0 ω)^2 ∂P) ≤ C^2)
    (hme : (∫ ω, scaled N M v₀ h k s 0 ω ∂P) ≤ 1) :
    let X := scaled N M v₀ h k t 0
    let Y := scaled N M v₀ h k s 0
    let Δ := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
    0 ≤ Δ ∧ (∫ ω, max (X ω - 1) 0 ∂P) ≤ Δ + C / Real.sqrt (m : ℝ) := by
  have ht' : t = (m : Time) * s := by exact_mod_cast ht
  let F := batch .output h s m 0 ∘ sampleScores N (marks ∘ M)
  let g := fun a : ℝ => (a - (s : ℝ) * v₀) / ((s : ℝ) * k)
  have hg : Measurable g := by unfold g; fun_prop
  have hc := cell_inputs hm
  have hF := block_law hc .output h s m 0
  have hz := (fromZero_int hc .output h 0 s).aemeasurable
  have hl (i : Fin m) : IdentDistrib (g ∘ samples F i) (scaled N M v₀ h k s 0) P P :=
    (sample_law hz hF i).comp hg
  have hd := (sample_indep hz hF).comp (fun _ => g) (fun _ => hg)
  refine join_bound hn hC (scaled_int hm v₀ h k t 0) hi h2 hme hl hd ?_
  filter_upwards [search_event hc.1] with ω hw
  have ha : ∑ i, samples F i ω ≤ scoreFromZero N (marks ∘ M) .output h 0 t ω := by
    rw [ht']
    exact gain_sum hw.1 hw.2 (marks (M ω)) s .output h m 0
  rw [Finset.sum_apply, scaled, ht]
  exact normalized_sum hs hk hn v₀ (fun i => samples F i ω) ha

end TetrominoDeposition.Cell.PhysicalExcess
