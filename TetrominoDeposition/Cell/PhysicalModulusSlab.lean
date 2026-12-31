/-
Le Chen. B09 slab factorization and independence on separated windows:
modSlab factors through stopped at window end and resumeAt at window start,
giving independence via markedRestart past/future independence.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCutPos
public import TetrominoDeposition.Cell.PhysicalScaleRatioProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace PhysicalModulus

/-- Factoring modSlab on (s₁, e₁] through the record stopped at c when e₁ ≤ c. -/
lemma modSlab_through_stopped {n : Counts} (hn : ∀ i, Monotone (n i)) (b : Marks)
    (s₁ e₁ c : Time) (hec : e₁ ≤ c) :
    modSlab n b s₁ e₁ =
      modSlab (stopped n b c).1 (stopped n b c).2 s₁ e₁ := by
  show resumeAt s₁ (stopped n b e₁) =
    resumeAt s₁ (stopped (stopped n b c).1 (stopped n b c).2 e₁)
  rw [Graphical.stop_twice hn b hec]

/-- Factoring modSlab on (c + d₁, c + d₂] through resumeAt c (its window (d₁, d₂]) when d₁ ≤ d₂. -/
lemma modSlab_through_resume {n : Counts} (hn : ∀ i, Monotone (n i)) (b : Marks)
    (c d₁ d₂ : Time) (hd : d₁ ≤ d₂) :
    modSlab n b (c + d₁) (c + d₂) =
      modSlab (resumeAt c (n, b)).1 (resumeAt c (n, b)).2 d₁ d₂ := by
  have hmin_all : ∀ t : Time, min (c + d₁ + t) (c + d₂) = c + min (d₁ + t) d₂ := by
    intro t
    rw [add_assoc c d₁ t]
    rcases le_total (d₁ + t) d₂ with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add le_rfl h)]
    · rw [min_eq_right h, min_eq_right (add_le_add le_rfl h)]
  have hmin_d1 : min (c + d₁) (c + d₂) = c + d₁ :=
    min_eq_left (add_le_add le_rfl hd)
  have hmin_d1' : min d₁ d₂ = d₁ := min_eq_left hd
  unfold modSlab
  apply Prod.ext
  · funext i t
    dsimp only [resumeAt, stopped]
    rw [hmin_all t, hmin_d1, hmin_d1']
    have hn1 : n i c ≤ n i (c + min (d₁ + t) d₂) := by
      apply hn i
      exact le_add_of_nonneg_right bot_le
    have hna1 : n i c ≤ n i (c + d₁) := hn i (le_add_of_nonneg_right bot_le)
    omega
  · funext p
    obtain ⟨i, j⟩ := p
    dsimp only [resumeAt, stopped]
    rw [hmin_d1, hmin_d1']
    have hna1 : n i c ≤ n i (c + d₁) := hn i (le_add_of_nonneg_right bot_le)
    have hna2 : n i c ≤ n i (c + d₂) := hn i (le_add_of_nonneg_right bot_le)
    have hna12 : n i (c + d₁) ≤ n i (c + d₂) := hn i (add_le_add le_rfl hd)
    split_ifs with h1 h2 <;> first
      | rfl
      | omega
      | (congr 2; omega)

/-- Independence of stopped and resumed record pairs from markedRestart. -/
lemma record_past_future_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (c : Time) :
    IndepFun (fun ω : Ω => stopped (N ω) (marks (M ω)) c)
      (fun ω : Ω => resumeAt c (N ω, marks (M ω))) P := by
  have hi := PhysicalScaleRatio.past_future_indep hM c
  exact hi.comp measurable_fst measurable_fst

/-- Functionals of modSlab on windows (s₁, e₁] and (c + d₁, c + d₂] with e₁ ≤ c
and d₁ ≤ d₂ are independent (a.s. factorization through past and future records). -/
lemma indepFun_modSlab_of_separated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M)
    (F G : Counts × Marks → ℝ) (hF : Measurable F) (hG : Measurable G)
    (s₁ e₁ c d₁ d₂ : Time) (hec : e₁ ≤ c) (hd : d₁ ≤ d₂) :
    IndepFun
      (fun ω : Ω => F (modSlab (N ω) (marks (M ω)) s₁ e₁))
      (fun ω : Ω => G (modSlab (N ω) (marks (M ω)) (c + d₁) (c + d₂))) P := by
  have hmono : ∀ᵐ ω ∂P, ∀ i, Monotone (N ω i) := by
    filter_upwards [hM.1.2.1] with ω hω i
    exact (hω i).2.1
  have hc := (record_past_future_indep hM c).comp
    (hF.comp (measurable_modSlab_pair s₁ e₁))
    (hG.comp (measurable_modSlab_pair d₁ d₂))
  apply hc.congr
  · filter_upwards [hmono] with ω hω
    exact (congrArg F (modSlab_through_stopped hω (marks (M ω)) s₁ e₁ c hec)).symm
  · filter_upwards [hmono] with ω hω
    exact (congrArg G (modSlab_through_resume hω (marks (M ω)) c d₁ d₂ hd)).symm

end PhysicalModulus

end TetrominoDeposition.Cell
