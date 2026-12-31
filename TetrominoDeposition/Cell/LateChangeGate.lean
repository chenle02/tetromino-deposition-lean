/-
Le Chen. Reading the far-site gate from the unchanged prefix. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateChangeTarget
public import TetrominoDeposition.Cell.LateRecoveryEvents
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateGate

/-- The events depend only on the finite race of the restarted word.
If s = t this word reads the empty time interval. -/
def boxFar (t s : Time) (y a i : ℤ) (d q : ℕ) : Set ClockField :=
  (fieldWord (-q : ℤ) (2*q+2) (t-s)) ⁻¹'
    {w | (d:ℤ) < |i - (w.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)).cut|}

def farGate (t s : Time) (y a i : ℤ) (d : ℕ) : Set ClockField :=
  ⋃ q : ℕ, ⋂ m : ℕ, boxFar t s y a i d (q+m)

lemma far_meas (t s : Time) (y a i : ℤ) (d : ℕ) : MeasurableSet (farGate t s y a i d) := by
  refine MeasurableSet.iUnion fun q => MeasurableSet.iInter fun m => ?_
  exact fieldWord_meas _ _ _ (show @MeasurableSet (List Launch) ⊤ _ from trivial)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t s : Time}

/-- The finite races eventually recover the true cut on good clocks. -/
lemma far_eq (hc : MarkedClocks α μ N M) (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) (d : ℕ) :
    gate N M s (farGate t s y a i d) =ᵐ[μ]
      {w | (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a|} := by
  filter_upwards [search_event hc.1] with w hw
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (race_line hw.1 hst (M w) y hy a)
  have he : ∀ (q : ℕ) (_ : Q ≤ q),
      prefixAt s (fieldOf (N w) (M w)) ∈ boxFar t s y a i d q ↔
        (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a| := by
    intro q hq
    simp only [boxFar, mem_preimage, prefixAt, fieldWord_restart _ _ hw.1.1 _ hst, mem_ofPred_eq]
    rw [← (hQ q hq).2.1]
    rfl
  simp only [gate, farGate, mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨q, hq⟩
    exact (he _ (Nat.le_add_left Q q)).mp (hq Q)
  · exact fun h => ⟨Q, fun m => (he _ (Nat.le_add_right Q m)).mpr h⟩

lemma counted_null (hc : MarkedClocks α μ N M) (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) (h : ℝ) : NullMeasurableSet (counted N M t s y a i h) μ := by
  refine (LateBound.event_null (counted_local i h) hc hst y hy a).congr ?_
  filter_upwards [search_event hc.1] with w hw
  change (Near _ _ _ h ∧ _) ↔ (_ ∧ _)
  rw [near_contact hw.1 hst, worth_eq (joint_best hw.1 hst (marks (M w)) y a)]
  rfl

omit [IsProbabilityMeasure μ] in
lemma failure_meas {i : ℤ} {ω c₀ K c h : ℝ} {lev : ℕ → ℕ} {u : ℕ → Time}
    {z : ℕ → ℤ} {G F : ℕ → Set ClockField}
    (hl : TestList μ N M s i ω c₀ K c h lev u z G F) :
    MeasurableSet (failed s G F) := by
  have eq : failed s G F = ⋃ k, (prefixAt s ⁻¹' G k) ∩ F k := by
    ext x
    simp [failed]
  rw [eq]
  refine MeasurableSet.iUnion fun k => ((restart_meas _) (hl.1 k).2.1).inter ?_
  obtain ⟨D, hD, hf⟩ := (hl.1 k).2.2.1
  rw [hf]
  exact region_meas _ hD

end LateGate

end TetrominoDeposition.Cell
