/-
Le Chen. L:mix-shell, the exchanges in one shell, in sticky units. A site of the shell keeps
or changes its field according to the radii that cover it, and in a window of the shell only
finitely many patterns occur. Port of Shells/Variables {Exchange, Orbit, Representatives}.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ShellTarget
public import TetrominoDeposition.Shells.Variables.Representatives

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies Tag)
open Shells.Variables (Band side span inner outer radius source source_neg Signature signature
  representative representative_eq side_true side_false side_meas radius_pos radius_mono
  radius_le_inner outer_eq)
open scoped Classical

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (t₀ D : ℝ)

lemma physical_mono {s t : ℝ} (h : s ≤ t) : X.physical s ≤ X.physical t :=
  Real.toNNReal_mono (div_le_div_of_nonneg_right h X.pos.le)

lemma physical_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X.physical (s + t) = X.physical s + X.physical t := by
  unfold Diagram.physical
  rw [add_div, Real.toNNReal_add (div_nonneg hs X.pos.le) (div_nonneg ht X.pos.le)]

lemma span_pos (I : Band) : 0 < span I := radius_pos _

lemma inner_nonneg (I : Band) : 0 ≤ inner I := by
  unfold Shells.Variables.inner
  split
  exacts [le_rfl, (span_pos I).le]

lemma physical_outer (I : Band) :
    X.physical (outer I) = X.physical (inner I) + X.physical (span I) :=
  physical_add X (inner_nonneg I) (span_pos I).le

/-- The half of a field that carries the shell I, inside I. -/
def ageHalf (I : Band) (Y : AxisZ) : RecordZ := ageCrop X I (side I.1 Y)

lemma ageCrop_meas (I : Band) : Measurable (ageCrop X I) := by
  unfold ageCrop
  fun_prop

lemma ageHalf_meas (I : Band) : Measurable (ageHalf X I) :=
  (ageCrop_meas X I).comp (side_meas _)

lemma ageRead_meas (I : Band) : Measurable (ageRead X I) :=
  ((ageHalf_meas X I).comp measurable_fst).prodMk ((ageHalf_meas X I).comp measurable_snd)

lemma side_read (I : Band) (z : Copies) (i : Bool) :
    side i (ageRead X I z) = ageHalf X I (side i z) := by cases i <;> rfl

lemma assign_cons (l : ℕ) (L : List ℕ) (z : Copies) :
    ageAssign X A t₀ D (l :: L) z =
      ageAssign X A t₀ D L (Cell.exchangeAt (ageCylinder X A t₀ D l) z) := rfl

lemma assign_append (L R : List ℕ) (z : Copies) :
    ageAssign X A t₀ D (L ++ R) z = ageAssign X A t₀ D R (ageAssign X A t₀ D L z) := by
  simp [ageAssign, Cell.assignment, List.foldl_append]

lemma assign_undo (L : List ℕ) (z : Copies) :
    ageAssign X A t₀ D L.reverse (ageAssign X A t₀ D L z) = z := by
  induction L generalizing z with
  | nil => rfl
  | cons l L ih =>
    rw [List.reverse_cons, assign_append, assign_cons X A t₀ D l L, ih]
    exact Cell.exchange_twice _ _

/-- The cylinder of radius 2^l contains the site p in the whole shell I. -/
def Covers (I : Band) (p : Tag) (l : ℕ) : Prop :=
  I.2 ≤ l ∧ |(p.1:ℝ)| ≤ D * A (max (radius l) t₀) ^ 2

lemma splice_early (I : Band) {b : Cell.Horizon} (p : Tag) (h : b p ≤ X.physical (inner I))
    (x y : RecordZ) : ageCrop X I (Cell.splice b x y) p = ageCrop X I x p := by
  funext t
  simp only [ageCrop, Cell.splice, min_eq_right h, min_eq_right (h.trans le_self_add)]
  ring

lemma splice_late (I : Band) {b : Cell.Horizon} (p : Tag) (h : X.physical (outer I) ≤ b p)
    (x y : RecordZ) : ageCrop X I (Cell.splice b x y) p = ageCrop X I y p := by
  rw [physical_outer] at h
  funext t
  have ht := (add_le_add_right (min_le_right t (X.physical (span I)))
    (X.physical (inner I))).trans h
  simp only [ageCrop, Cell.splice, min_eq_left ht, min_eq_left (le_self_add.trans h),
    sub_self, add_zero]

lemma crop_splice (I : Band) (p : Tag) (l : ℕ) (x y : RecordZ) :
    ageCrop X I (Cell.splice (ageCylinder X A t₀ D l) x y) p =
      if Covers A t₀ D I p l then ageCrop X I y p else ageCrop X I x p := by
  split
  next h =>
    refine splice_late X I p ?_ _ _
    simp only [ageCylinder, h.2, ite_true, outer_eq]
    exact physical_mono X (radius_mono h.1)
  next h =>
    refine splice_early X I p ?_ _ _
    unfold ageCylinder
    split
    next h' => exact physical_mono X (radius_le_inner (lt_of_not_ge fun hl => h ⟨hl, h'⟩) _)
    next => exact zero_le

lemma read_exchange (I : Band) (p : Tag) (l : ℕ) (z : Copies) (b : Bool) :
    side b (ageRead X I (Cell.exchangeAt (ageCylinder X A t₀ D l) z)) p =
      side (if Covers A t₀ D I p l then !b else b) (ageRead X I z) p := by
  have hh : ∀ Y Z : AxisZ, side I.1 (Cell.refill (ageCylinder X A t₀ D l) Y Z) =
      Cell.splice (ageCylinder X A t₀ D l) (side I.1 Y) (side I.1 Z) := by
    intro Y Z
    unfold side
    split <;> rfl
  by_cases h : Covers A t₀ D I p l <;>
    cases b <;> simp only [ageRead, Cell.exchangeAt, side_true, side_false, hh, crop_splice,
      h, ite_true, ite_false] <;> rfl

/-- The field that is seen at the site p after the exchanges L. -/
lemma read_assign (I : Band) (L : List ℕ) (z : Copies) (b : Bool) (p : Tag) :
    side b (ageRead X I (ageAssign X A t₀ D L z)) p =
      side (source (Covers A t₀ D I p) L b) (ageRead X I z) p := by
  induction L generalizing z with
  | nil => rfl
  | cons l L ih =>
    rw [assign_cons, ih, read_exchange]
    rfl

/-- The exchanges L on what is seen in the shell. -/
def ageAct (I : Band) (L : List ℕ) (x : RecordZ × RecordZ) : RecordZ × RecordZ :=
  (fun p => side (source (Covers A t₀ D I p) L true) x p,
   fun p => side (source (Covers A t₀ D I p) L false) x p)

lemma ageAct_meas (I : Band) (L : List ℕ) : Measurable (ageAct A t₀ D I L) :=
  (Measurable.of_eval fun p => (side_meas (source (Covers A t₀ D I p) L true)).eval).prodMk
    (Measurable.of_eval fun p => (side_meas (source (Covers A t₀ D I p) L false)).eval)

lemma ageAct_eq (I : Band) (L : List ℕ) (z : Copies) :
    ageAct A t₀ D I L (ageRead X I z) = ageRead X I (ageAssign X A t₀ D L z) :=
  Prod.ext (funext fun p => (read_assign X A t₀ D I L z true p).symm)
    (funext fun p => (read_assign X A t₀ D I L z false p).symm)

/-- The pairs from which some list of exchanges leads to E. -/
def ageOrbit (I : Band) (E : Set (RecordZ × RecordZ)) : Set (RecordZ × RecordZ) :=
  {x | ∃ L, ageAct A t₀ D I L x ∈ E}

lemma ageOrbit_meas (I : Band) {E : Set (RecordZ × RecordZ)} (h : MeasurableSet E) :
    MeasurableSet (ageOrbit A t₀ D I E) := by
  unfold ageOrbit
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun L => h.preimage (ageAct_meas A t₀ D I L)

lemma orbit_read (I : Band) (E : Set (RecordZ × RecordZ)) (z : Copies) :
    ageRead X I z ∈ ageOrbit A t₀ D I E ↔ ∃ L, ageRead X I (ageAssign X A t₀ D L z) ∈ E := by
  change (∃ L, ageAct A t₀ D I L (ageRead X I z) ∈ E) ↔ _
  simp only [ageAct_eq]

lemma orbit_exchange (I : Band) (E : Set (RecordZ × RecordZ)) (l : ℕ) (z : Copies) :
    ageRead X I (Cell.exchangeAt (ageCylinder X A t₀ D l) z) ∈ ageOrbit A t₀ D I E ↔
      ageRead X I z ∈ ageOrbit A t₀ D I E := by
  rw [orbit_read, orbit_read]
  constructor
  · rintro ⟨R, h⟩
    exact ⟨l :: R, h⟩
  · rintro ⟨R, h⟩
    exact ⟨l :: R, by rw [assign_cons, Cell.exchange_twice]; exact h⟩

/-- The window of number k reaches as far as the kth larger cylinder with D = 1. -/
def ageReach (I : Band) (k : ℕ) : ℝ := A (max (radius (I.2 + k)) t₀) ^ 2

variable {A t₀ D}

lemma first_cover (hA : MonotoneOn A (Ici t₀)) (h0 : ∀ s, t₀ ≤ s → 0 ≤ A s) (hD : 1 ≤ D)
    (I : Band) (k : ℕ) {p : Tag} (hp : |(p.1:ℝ)| ≤ ageReach A t₀ I k) :
    ∃ i : Fin (k+1), Covers A t₀ D I p = fun l => I.2 + i.val ≤ l := by
  have top : Covers A t₀ D I p (I.2+k) := ⟨Nat.le_add_right _ _,
    hp.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hp) hD)⟩
  have ex := show ∃ l, Covers A t₀ D I p l from ⟨_, top⟩
  have hl := Nat.find_spec ex
  have hu := Nat.find_min' ex top
  refine ⟨⟨Nat.find ex - I.2, by omega⟩, ?_⟩
  funext l
  simp only [Nat.add_sub_of_le hl.1]
  refine propext ⟨Nat.find_min' ex, fun he => ⟨hl.1.trans he, hl.2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 _ (le_max_right _ _))
    (hA (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ (radius_mono he))) 2)
    (by linarith)

/-- In the window k the list L and its representative show the same fields. -/
theorem agreement (hA : MonotoneOn A (Ici t₀)) (h0 : ∀ s, t₀ ≤ s → 0 ≤ A s) (hD : 1 ≤ D)
    (I : Band) (k : ℕ) (L : List ℕ) (z : Copies) (b : Bool) {p : Tag}
    (hp : |(p.1:ℝ)| ≤ ageReach A t₀ I k) :
    ageHalf X I (side b (ageAssign X A t₀ D (representative I k (signature I k L)) z)) p =
      ageHalf X I (side b (ageAssign X A t₀ D L z)) p := by
  obtain ⟨i, hi⟩ := first_cover hA h0 hD I k hp
  have hs := congrFun (representative_eq I k L) i
  change source (fun l => I.2 + i.val ≤ l) (representative I k (signature I k L)) true =
    source (fun l => I.2 + i.val ≤ l) L true at hs
  rw [← side_read, ← side_read, read_assign, read_assign X A t₀ D I L, hi]
  cases b
  · rw [source_neg, source_neg _ L, hs]
  · rw [hs]

end TetrominoDeposition.Mix.Shell
