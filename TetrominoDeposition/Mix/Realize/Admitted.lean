/-
Le Chen. The clause `paths` at one radius of the list, and the inner
shell tests under the exchanges, in sticky units. Book, Chapter 19. After
`Exchange/Radii/Paths` and `Exchange/Radii/Lists`.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Exchange.Match (Bounds hole assigned)
open Shells
open Shells.Variables (Band side radius)
open Cell (AxisZ RecordZ Copies Horizon Tag)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ} {t₀ D : ℝ}

/-- The assignments of D10 are those of X10 at the physical radius. -/
lemma assigned_units (j : ℕ) (z : Copies) (k l : Bool) :
    cutAssigned (cutUnits X (radius j) (A (radius j))) D z k l =
      assigned (ageScales X A) (ageRadius X j) D z k l := by
  unfold cutAssigned assigned
  rw [ageRadius, hole_units]

/-- The assignments of D10 are assignments of the shell tests, from the first age on. -/
lemma assigned_age {j : ℕ} (h : t₀ ≤ radius j) (z : Copies) (k l : Bool) :
    ∃ L : List ℕ, (∀ i ∈ L, i ≤ j) ∧
      cutAssigned (cutUnits X (radius j) (A (radius j))) D z k l =
        side k (ageAssign X A t₀ D L z) := by
  rw [assigned_units]
  unfold assigned
  split_ifs with hk
  · exact ⟨[], by simp, rfl⟩
  · refine ⟨[j], by simp, ?_⟩
    rw [hole_age h]
    rfl

variable {C : ℝ → ℤ → AxisZ → AxisZ} {H : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs}

/-- The clause `paths` at one radius, from the path tests there. -/
theorem list_admitted (hC : Translates C) (op : Operations C H G swap fill) {E : Bounds}
    {Φ : Finset (ℝ × ℝ × ℝ)} {h : ℝ} {n j : ℕ} (ht : t₀ ≤ radius j) {z : Pairs}
    {good' : Set Copies} (hz : z ∈ Plain C H G good' (h * ageRadius X j))
    (hp : PathTests X A t₀ D E Φ h n j (view C H z)) :
    CutAdmitted E Φ (cutUnits X (radius j) (A (radius j))) (rawSpeed X) D h
      ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) (view C H z) := by
  intro k l
  obtain ⟨h1, h2⟩ := assigned_regular (S := ageScales X A) (r := ageRadius X j) (D := D)
    hC op hz.1 k l
  rw [← assigned_units] at h1 h2
  refine ⟨h1, fun p => ⟨fun g => ?_, fun g => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := h2 _ p g
    exact (hz.2.2 i p).1 hi
  · obtain ⟨i, hi⟩ := h2 _ p g
    exact (hz.2.2 i p).2 hi
  · obtain ⟨L, hL, e⟩ := assigned_age (X := X) (A := A) (D := D) ht (view C H z) k l
    rw [e]
    exact hp L hL k

variable {U : Band → ℕ → RecordZ × RecordZ → ℝ} {κ Z F h : ℝ}

/-- The inner shell tests are kept by the exchange at this and every smaller radius. -/
lemma age_swap (op : Operations C H G swap fill) (hU : ShellReaders X A t₀ D F U) {l j : ℕ}
    (hl : l ≤ j) (ht : t₀ ≤ radius l) (z : Pairs) :
    view C H (swap (hole (ageScales X A) (ageRadius X l) D 1) z) ∈ ageInside X U κ Z h j ↔
      view C H z ∈ ageInside X U κ Z h j := by
  rw [hole_age ht]
  exact swap_test op (fun Y => forall_congr' fun I => imp_congr_right fun _ =>
    test_exchange hU I hl Y) z

/-- The shell event of a patch is the whole test at the points of K. -/
lemma event_age {j : ℕ} {K : Set Pairs} {z : Pairs} :
    z ∈ (view C H ⁻¹' ageInside X U κ Z h j ∩ K) ∩ view C H ⁻¹' ageOutside X U κ Z h j ↔
      view C H z ∈ shellsGood X U κ Z j ∧ z ∈ K := by
  rw [good_split h j]
  simp only [mem_inter_iff, mem_preimage]
  tauto

end OneDiagram

end TetrominoDeposition.Mix.Realize
