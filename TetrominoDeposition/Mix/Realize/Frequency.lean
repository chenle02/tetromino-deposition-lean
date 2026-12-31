/-
Le Chen. The clause `frequency` over the list. The set of the shell
tests in which many radii fail is measurable, and at the two cuts it is the excess of the
list. Book, Chapter 19. After `Exchange/Radii/Shell`.
-/
module

public import TetrominoDeposition.Mix.Realize.Tests
public import TetrominoDeposition.Exchange.Radii.Shell

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Shells.Variables (Band indices)
open Cell (AxisZ RecordZ Copies)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {U : Band → ℕ → RecordZ × RecordZ → ℝ}
  {κ Z ξ e η n : ℝ} {A : ℝ → ℝ} {t₀ D F : ℝ}

lemma good_meas (hU : ShellReaders X A t₀ D F U) (j : ℕ) :
    MeasurableSet (shellsGood X U κ Z j) := by
  rw [good_split 1 j]
  exact (inside_meas hU 1 j).inter (outside_meas hU 1 j)

open scoped Classical in
/-- Many radii are missed exactly if the failing ones are more than the fraction η. -/
lemma missed_iff {z : Copies} : z ∈ shellsMissed X U κ Z ξ e η n ↔
    η * (indices ξ e n).card <
      (((indices ξ e n).filter fun j => z ∉ shellsGood X U κ Z j).card : ℝ) := by
  constructor
  · intro h
    by_contra! hn
    exact h ⟨_, Finset.filter_subset _ _, hn, fun j hj hnj =>
      by_contra fun g => hnj (Finset.mem_filter.2 ⟨hj, g⟩)⟩
  · rintro h ⟨J, -, hc, hg⟩
    have h1 : ((indices ξ e n).filter fun j => z ∉ shellsGood X U κ Z j) ⊆ J := fun j hj =>
      by_contra fun hn => (Finset.mem_filter.1 hj).2 (hg j (Finset.mem_filter.1 hj).1 hn)
    have h2 : (((indices ξ e n).filter fun j => z ∉ shellsGood X U κ Z j).card : ℝ) ≤ J.card := by
      exact_mod_cast Finset.card_le_card h1
    linarith

lemma missed_meas (hU : ShellReaders X A t₀ D F U) :
    MeasurableSet (shellsMissed X U κ Z ξ e η n) := by
  classical
  have e1 : shellsMissed X U κ Z ξ e η n = {z | η * (indices ξ e n).card <
      ∑ j ∈ indices ξ e n, if z ∈ (shellsGood X U κ Z j)ᶜ then (1:ℝ) else 0} := by
    ext z
    rw [missed_iff, mem_ofPred_eq, Finset.card_filter]
    push_cast
    rfl
  rw [e1]
  exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
    Measurable.ite (good_meas hU j).compl measurable_const measurable_const)

end OneDiagram

variable {X : Diagram Clock} {U : Band → ℕ → RecordZ × RecordZ → ℝ} {κ Z : ℝ}
  {C : ℝ → ℤ → AxisZ → AxisZ} {H : ℝ}

/-- The shell tests fail about the two cuts at the i-th radius. -/
def missedAt (X : Diagram Clock) (C : ℝ → ℤ → AxisZ → AxisZ) (H : ℝ)
    (U : Band → ℕ → RecordZ × RecordZ → ℝ) (κ Z ρ n : ℝ) (i : Fin (Ordered.dyadicCount n ρ)) :
    Set Pairs :=
  (view C H ⁻¹' shellsGood X U κ Z (level ρ n i))ᶜ

/-- The two counts of bad radii agree. -/
lemma missed_view {ρ n : ℝ} : Ordered.excess (missedAt X C H U κ Z ρ n) =
    view C H ⁻¹' shellsMissed X U κ Z (1-ρ/2) (1-ρ/4) (1/100) n := by
  classical
  ext z
  have hc : (indices (1-ρ/2) (1-ρ/4) n).card = Ordered.dyadicCount n ρ := by
    simp [indices, Ordered.dyadicCount]
  have hf : Ordered.failures (missedAt X C H U κ Z ρ n) z =
      ((indices (1-ρ/2) (1-ρ/4) n).filter fun j =>
        view C H z ∉ shellsGood X U κ Z j).card := by
    rw [Finset.card_filter, indices, Finset.sum_Ico_eq_sum_range, Finset.sum_range,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [missedAt, level, mem_compl_iff, mem_preimage]
    rfl
  rw [mem_preimage, missed_iff, hc]
  simp only [Ordered.excess, mem_ofPred_eq, hf]
  rw [← @Nat.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> linarith

/-- The clause `frequency` of `Ordered.Shells`. The shell events may differ from the tests off a set
K of full measure. -/
theorem list_frequency {τ : Measure Cut}
    (hv : MeasurePreserving (view C H) (Ordered.jointLaw τ X.law) (copiesLaw X))
    {A : ℝ → ℝ} {t₀ D F : ℝ} (hU : ShellReaders X A t₀ D F U) {ρ n η : ℝ}
    (hb : (copiesLaw X).real (shellsMissed X U κ Z (1-ρ/2) (1-ρ/4) (1/100) n) ≤ η) {K : Set Pairs}
    (hK : ∀ᵐ z ∂Ordered.jointLaw τ X.law, z ∈ K)
    {E : Fin (Ordered.dyadicCount n ρ) → Set Pairs}
    (hE : ∀ i, ∀ z ∈ K, z ∈ E i ↔ z ∈ missedAt X C H U κ Z ρ n i) :
    (Ordered.jointLaw τ X.law).real (Ordered.excess E) ≤ η := by
  classical
  have h1 : (Ordered.jointLaw τ X.law).real (Ordered.excess E) =
      (Ordered.jointLaw τ X.law).real (Ordered.excess (missedAt X C H U κ Z ρ n)) := by
    refine measureReal_congr (hK.mono fun z hz => ?_)
    have e : Ordered.failures E z = Ordered.failures (missedAt X C H U κ Z ρ n) z :=
      Finset.sum_congr rfl fun i _ => by simp only [hE i z hz]
    simp only [Ordered.excess, mem_ofPred_eq, e]
  rw [h1, missed_view, measureReal_def, hv.measure_preimage (missed_meas hU).nullMeasurableSet]
  exact hb

end TetrominoDeposition.Mix.Realize
