/- Le Chen. Two chances (row 4, unit 4F): events of the paired words are measurable in the record,
and the letters missing I₁ have the same law under duplication and under splitting. Book, Chapter
17. -/
module

public import TetrominoDeposition.Ring.TwoChances.Chrono
public import TetrominoDeposition.Ring.ProgramMean
public import TetrominoDeposition.Ring.Lift.RingLaw
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

attribute [local instance] programSpace programSingleton

namespace TwoChances

variable {L : ℕ} [NeZero L]

/-! ### Measurability through the countable value type of the word -/

lemma fam_fill (D : List (Background (2*L))) (e : Bool) (n : Counts) (b : Cell.Bits) (T : Time) :
    fam L D e n b T = fill (arcs L) (program (total (sites (2*L) n)) T 0 (upto D T)) (slots L e n b) := by
  rw [fam, paired_eq, ← fill_eq]

lemma slots_meas (e : Bool) : Measurable (fun p : Counts × Cell.Bits => slots L e p.1 p.2) :=
  Measurable.of_eval fun k =>
    (measurable_of_countable (fun a : Letter (2*L) => (((a.1, e), a.2) : Slot (2*L)))).comp
      (letter_meas (2*L) k)

lemma prog_meas (T : Time) (D : List (Background (2*L))) :
    Measurable (fun p : Counts × Cell.Bits => program (total (sites (2*L) p.1)) T 0 D) :=
  (program_meas T D).comp (((total_meas _).comp (sites_meas _)).comp measurable_fst)

/-- Every event of the paired word through T is measurable in the record. -/
lemma fam_event (D : List (Background (2*L))) (e : Bool) (T : Time) (Q : List (Letter (2*L)) → Prop) :
    MeasurableSet {p : Counts × Cell.Bits | Q (fam L D e p.1 p.2 T)} := by
  classical
  let F := fun (x : Program (2*L)) (z : ℕ → Slot (2*L)) =>
    ({w | Q w}.indicator (1 : List (Letter (2*L)) → ℝ)) (fill (arcs L) x z)
  have m : Measurable (uncurry F) := measurable_from_prod_countable_right fun x =>
    fill_meas (arcs L) x ({w | Q w}.indicator (1 : List (Letter (2*L)) → ℝ))
  have hf : Measurable (fun p : Counts × Cell.Bits =>
      F (program (total (sites (2*L) p.1)) T 0 (upto D T)) (slots L e p.1 p.2)) :=
    m.comp ((prog_meas T (upto D T)).prodMk (slots_meas e))
  have he : {p : Counts × Cell.Bits | Q (fam L D e p.1 p.2 T)} =
      (fun p : Counts × Cell.Bits =>
        F (program (total (sites (2*L) p.1)) T 0 (upto D T)) (slots L e p.1 p.2)) ⁻¹' {1} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, F, fam_fill]
    by_cases hq : Q (fill (arcs L) (program (total (sites (2*L) p.1)) T 0 (upto D T))
      (slots L e p.1 p.2))
    · simp [hq]
    · simp [hq]
  rw [he]
  exact hf (measurableSet_singleton 1)

/-! ### Duplication against splitting off I₁ -/

/-- A permutation of the lines acting on the sites as `tau`. -/
def tauLines (L : ℕ) [NeZero L] : Equiv.Perm ℤ := linePerm (2*L) (tau L) (tau_tau (L := L))

lemma tauLines_val (i : ZMod (2*L)) :
    tauLines L ((i.val : ℕ) : ℤ) = (((tauPerm L i).val : ℕ) : ℤ) :=
  linePerm_val _ _ i

lemma tauPerm_symm (i : ZMod (2*L)) : (tauPerm L).symm i = tau L i := by
  rw [Equiv.symm_apply_eq]
  exact (tau_tau i).symm

/-- Off I₁, duplication of a record reads as splitting of the relabelled record. -/
lemma fam_false_filter (D : List (Background (2*L))) (n : Counts) (b : Cell.Bits) (T : Time) :
    (fam L D false n b T).filter (keepOut (I1 L)) =
      (fam L D true (reCounts (tauLines L) n) (reBits (tauLines L) b) T).filter
        (keepOut (I1 L)) := by
  rw [fam, fam, paired_eq, paired_eq, filter_fillE, filter_fillE]
  have hs : sites (2*L) (reCounts (tauLines L) n) = fun i => sites (2*L) n (tauPerm L i) :=
    sites_perm _ _ tauLines_val n
  have ht : total (sites (2*L) (reCounts (tauLines L) n)) = total (sites (2*L) n) := by
    rw [hs]; funext t; exact total_perm _ _ t
  rw [ht]
  apply fillE_congr
  intro k
  have hl := letter_perm (tauLines L) (tauPerm L) tauLines_val n b k (fun j _ => by
    rw [hs]
    exact anchor_perm _ _ j (Or.inl (by rw [tauPerm_symm]; exact tau_zero)))
  simp only [slots, hl, tauPerm_symm]
  exact emit_false _ _

/-- Paths missing I₁ see only the letters off I₁. -/
lemma missBelow_filter {u : List (Letter (2*L))} (hc : ∀ a ∈ u, isCell a.2) (h : ℝ) :
    missBelow u h ↔ missBelow (u.filter (keepOut (I1 L))) h := by
  have hf : u.filter (keepOut (I1 L)) =
      u.filter (fun a => @decide (a.1 ∉ I1 L) (Classical.propDecidable _)) :=
    List.filter_congr fun a _ => by unfold keepOut; exact decide_eq_decide.mpr Iff.rfl
  have key : ∀ {x y q : ℤ} {V : Set ℤ}, Disjoint V (arc L 1) →
      (traceRing u x y q V ↔ traceRing (u.filter (keepOut (I1 L))) x y q V) := by
    intro x y q V hV
    rw [hf]
    exact trace_filter (fun i => i ∉ I1 L) u (fun a ha _ => hc a ha)
      (fun z hz hz1 => hV.notMem_of_mem_left hz ((mem_I1 z).mp hz1))
  constructor
  · intro hm x y q V ht hV
    exact hm x y q V ((key hV).mpr ht) hV
  · intro hm x y q V ht hV
    exact hm x y q V ((key hV).mp ht) hV

/-- The probability that every path missing I₁ stays below h
is the same under duplication and under splitting. -/
lemma law_miss {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits} (hmc : MarkedClocks α P N K)
    {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (T : Time) (h : ℝ) :
    P.real {ω | missBelow (fam L D false (N ω) (K ω) T) h} =
      P.real {ω | missBelow (fam L D true (N ω) (K ω) T) h} := by
  let σ := tauLines L
  let S := {p : Counts × Cell.Bits | missBelow (fam L D true p.1 p.2 T) h}
  have hS : MeasurableSet S := fam_event D true T (fun w => missBelow w h)
  have hid : IdentDistrib (fun ω => ((reCounts σ ∘ N) ω, (reBits σ ∘ K) ω))
      (fun ω => (N ω, K ω)) P P :=
    Cell.input_law (relabel_inputs σ hmc) hmc
  have e1 : {ω | missBelow (fam L D false (N ω) (K ω) T) h} =
      (fun ω => ((reCounts σ ∘ N) ω, (reBits σ ∘ K) ω)) ⁻¹' S := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, comp_apply, S]
    rw [missBelow_filter (fam_cells hs false _ _ T), fam_false_filter,
      ← missBelow_filter (fam_cells hs true _ _ T)]
  have e2 : {ω | missBelow (fam L D true (N ω) (K ω) T) h} = (fun ω => (N ω, K ω)) ⁻¹' S := rfl
  rw [e1, e2, measureReal_def, measureReal_def, hid.measure_mem_eq hS]

end TwoChances

end TetrominoDeposition.Ring
