/-
Le Chen. L:mix-shell, the variables U_I. For each shell, each integer n and each window k
there is a test set of what one half shows in the shell. The variable is one plus the least n
for which some list of exchanges leads to a pair that passes all tests at all representatives.
It does not depend on the radius 2^m. Port of Shells/Variables {Restrictions, Windows,
WindowTail, FirstPass, Vector, Threshold}. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Regular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies Tag Observation stored)
open Shells.Variables (Band side span inner outer radius Signature signature representative
  precision geometric_union price_signatures least least_spec least_le least_meas side_meas
  side_law intervals_disjoint copy_indep together_indep sampled sample_law outer_eq radius_mono
  radius_pos indep_pull)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The test sets: C is the constant of their tails. -/
structure Tests (C : ℝ) (E : Band → ℕ → ℕ → Set RecordZ) : Prop where
  one : 1 ≤ C
  meas : ∀ I n k, MeasurableSet (E I n k)
  tail : ∀ I n k, (X.law.map (stored X.N X.B)).real {x | ageCrop X I x ∉ E I n k} ≤
    C * Real.exp (-precision n k)

variable (A : ℝ → ℝ) (t₀ D : ℝ) (E : Band → ℕ → ℕ → Set RecordZ)

/-- Every representative passes in every window. -/
def ageTrials (I : Band) (n : ℕ) : Set (RecordZ × RecordZ) :=
  {z | ∀ k, ∀ s : Signature k, ∀ i, side i (ageAct A t₀ D I (representative I k s) z) ∈ E I n k}

def ageReady (I : Band) (n : ℕ) : Set (RecordZ × RecordZ) :=
  ageOrbit A t₀ D I (ageTrials A t₀ D E I n)

/-- The least n at which the tests are passed. -/
def ticket (I : Band) (x : RecordZ × RecordZ) : ℕ := least fun n => x ∈ ageReady A t₀ D E I n

/-- The variable U_I(2^m) of L:mix-shell. -/
def reader (I : Band) (_ : ℕ) (x : RecordZ × RecordZ) : ℝ := (ticket A t₀ D E I x : ℝ) + 1

variable {X E} {C : ℝ}

lemma ready_meas (hE : Tests X C E) (I : Band) (n : ℕ) :
    MeasurableSet (ageReady A t₀ D E I n) := by
  apply ageOrbit_meas
  unfold ageTrials
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun i => ?_
  exact (hE.meas I n k).preimage ((side_meas i).comp (ageAct_meas _ _ _ _ _))

lemma reader_meas (hE : Tests X C E) (I : Band) (m : ℕ) : Measurable (reader A t₀ D E I m) := by
  have hm : Measurable (ticket A t₀ D E I) := least_meas (p := fun x n =>
    x ∈ ageReady A t₀ D E I n) (fun n => ready_meas A t₀ D hE I n)
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ) + 1)).comp hm

lemma reader_invariant (I : Band) (m l : ℕ) (z : Copies) :
    reader A t₀ D E I m (ageRead X I (Cell.exchangeAt (ageCylinder X A t₀ D l) z)) =
      reader A t₀ D E I m (ageRead X I z) := by
  have e : (fun n => ageRead X I (Cell.exchangeAt (ageCylinder X A t₀ D l) z) ∈
      ageReady A t₀ D E I n) = fun n => ageRead X I z ∈ ageReady A t₀ D E I n :=
    funext fun n => propext (orbit_exchange X A t₀ D I _ l z)
  unfold reader ticket
  rw [e]

/-- What a half shows in the shell, after exchanges, has the law of a crop. -/
lemma selected_law (I : Band) (L : List ℕ) (i : Bool) :
    MeasurePreserving (fun z => side i (ageAct A t₀ D I L (ageRead X I z)))
      (copiesLaw X) ((X.law.map (stored X.N X.B)).map (ageCrop X I)) := by
  have := Cell.stored_prob X.clocks
  let Q := X.law.map (stored X.N X.B)
  have hh : MeasurePreserving (ageCrop X I) Q (Q.map (ageCrop X I)) := ⟨ageCrop_meas X I, rfl⟩
  have hl := (hh.comp (side_law Q I.1)).comp ((side_law (Q.prod Q) i).comp
    (Cell.assignment_law X.clocks (L.map (ageCylinder X A t₀ D))))
  simp only [ageAct_eq]
  cases i <;> exact hl

variable (X) in
lemma copies_prob : IsProbabilityMeasure (copiesLaw X) := by
  have := Cell.stored_prob X.clocks
  unfold copiesLaw
  infer_instance

theorem ready_tail (hE : Tests X C E) (I : Band) (n : ℕ) :
    (copiesLaw X).real {z | ageRead X I z ∉ ageReady A t₀ D E I n} ≤
      2 * (C * Real.exp (-((n:ℝ)+1))) := by
  have := copies_prob X
  let T := fun (k : ℕ) (s : Signature k × Bool) => {z : Copies |
    side s.2 (ageAct A t₀ D I (representative I k s.1) (ageRead X I z)) ∉ E I n k}
  have hs : {z | ageRead X I z ∉ ageReady A t₀ D E I n} ⊆ ⋃ k, ⋃ s, T k s := by
    intro z hz
    by_contra hn
    refine hz ⟨[], fun k s i => ?_⟩
    by_contra hn'
    exact hn (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨(s,i), hn'⟩⟩)
  have hC : 0 ≤ C := zero_le_one.trans hE.one
  refine (measureReal_mono hs).trans (geometric_union (by positivity) fun k => ?_)
  rw [← price_signatures]
  refine (measureReal_iUnion_fintype_le (T k)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun s _ => ?_
  have heq := (selected_law (X := X) A t₀ D I (representative I k s.1) s.2).measureReal_preimage
    (hE.meas I n k).compl.nullMeasurableSet
  refine (heq.trans ?_).trans_le (hE.tail I n k)
  rw [measureReal_def, Measure.map_apply (ageCrop_meas X I) (hE.meas I n k).compl]
  rfl

theorem reader_tail (hE : Tests X C E) (I : Band) (y : ℝ) (hy : 1 ≤ y) :
    (copiesLaw X).real {z | ∃ m, y < reader A t₀ D E I m (ageRead X I z)} ≤
      2 * C * Real.exp 1 * Real.exp (-y) := by
  have := copies_prob X
  have hC : 0 < C := zero_lt_one.trans_le hE.one
  let n := ⌊y⌋₊ - 1
  have hn : (n:ℝ)+1 = ⌊y⌋₊ := by
    rw [show n = ⌊y⌋₊ - 1 from rfl, Nat.cast_sub (Nat.floor_pos.mpr hy)]
    simp
  have hs : {z | ∃ m, y < reader A t₀ D E I m (ageRead X I z)} ⊆
      {z | ageRead X I z ∉ ageReady A t₀ D E I n} := by
    rintro z ⟨m, hm⟩ hz
    have hl : ticket A t₀ D E I (ageRead X I z) ≤ n :=
      least_le (p := fun k => ageRead X I z ∈ ageReady A t₀ D E I k) hz
    have hl' : (ticket A t₀ D E I (ageRead X I z) : ℝ) ≤ n := Nat.cast_le.mpr hl
    have := Nat.floor_le (zero_le_one.trans hy)
    unfold reader at hm
    linarith
  refine ((measureReal_mono hs).trans (ready_tail A t₀ D hE I n)).trans ?_
  rw [← mul_assoc, mul_assoc (2*C), ← Real.exp_add, hn]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one y]))
    (by positivity)

/-- Almost surely the tests are passed at the ticket. -/
theorem pass_ae (hE : Tests X C E) : ∀ᵐ z ∂copiesLaw X, ∀ I,
    ageRead X I z ∈ ageReady A t₀ D E I (ticket A t₀ D E I (ageRead X I z)) := by
  have := copies_prob X
  rw [ae_all_iff]
  intro I
  have hs : ∀ᵐ z ∂copiesLaw X, ∃ n, ageRead X I z ∈ ageReady A t₀ D E I n := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hl := (((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ht))).const_mul C).const_mul (2:ℝ)
    simp only [mul_zero] at hl
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    refine (measureReal_mono ?_).trans (ready_tail A t₀ D hE I n)
    exact fun z hz h' => hz ⟨n, h'⟩
  filter_upwards [hs] with z hz
  exact least_spec (p := fun n => ageRead X I z ∈ ageReady A t₀ D E I n) hz

section Independence

variable (X)

/-- The ages of the shell, away from zero, in physical time. -/
def ageInterval (I : Band) : Set ℝ≥0 := Ioc (X.physical (inner I)) (X.physical (outer I))

lemma ages_disjoint (b : Bool) : Pairwise (Disjoint on fun j : ℕ => ageInterval X (b,j)) := by
  have key {i j : ℕ} (h : i < j) : Disjoint (ageInterval X (b,i)) (ageInterval X (b,j)) := by
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have : outer (b,i) ≤ inner (b,j) := by
      rw [outer_eq]
      exact Shells.Variables.radius_le_inner h b
    exact (hj.1.trans_le hi.2).not_ge (physical_mono X this)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key h, (key h).symm]

def ageRegion (I : Band) (r : Observation → ℕ) : RecordZ := fun p t =>
  r (p, X.physical (inner I), X.physical (inner I) + min t (X.physical (span I)))

lemma region_crop (I : Band) (x : Cell.ClockField) (hm : ∀ p, Monotone (x p)) :
    ageRegion X I (Cell.region (fun _ => ageInterval X I) x) =
      ageCrop X I (Cell.storeField x) := by
  funext p t
  have le : X.physical (inner I) ≤ X.physical (inner I) + min t (X.physical (span I)) :=
    le_self_add
  have sub : Ioc (X.physical (inner I)) (X.physical (inner I) + min t (X.physical (span I))) ⊆
      ageInterval X I :=
    Ioc_subset_Ioc_right (by rw [physical_outer]; gcongr; apply min_le_right)
  simp only [ageRegion, Cell.region, le, sub, and_self, ite_true, ageCrop,
    Cell.storeField, Int.ofNat_sub (hm p le)]

lemma crops_independent (b : Bool) :
    iIndepFun (fun j : ℕ => ageCrop X (b,j)) (X.law.map (stored X.N X.B)) := by
  have := Cell.stored_prob X.clocks
  rw [← indep_pull (show MeasurePreserving (stored X.N X.B) X.law
    (X.law.map (stored X.N X.B)) from ⟨Cell.stored_meas X.clocks, rfl⟩)
    (fun j => ageCrop_meas X (b,j))]
  have hi := Cell.regions_independent X.clocks
    (A := fun (j : ℕ) (_ : Tag) => ageInterval X (b,j)) (fun _ => ages_disjoint X b)
  refine iIndepFun.congr ?_ (hi.comp (fun j => ageRegion X (b,j))
    (fun j => by unfold ageRegion; fun_prop))
  intro j
  filter_upwards [Cell.field_paths X.clocks] with ω hω
  exact region_crop X _ _ (fun p => (hω p).2)

theorem reads_independent : iIndepFun (ageRead X) (copiesLaw X) := by
  have := Cell.stored_prob X.clocks
  exact together_indep (ageHalf_meas X) (copy_indep (g := fun b j => ageCrop X (b,j))
    (fun b j => ageCrop_meas X (b,j)) (crops_independent X))

end Independence

/-- The variables of L:mix-shell from any family of tests. -/
theorem readers_of (hE : Tests X C E) :
    ShellReaders X A t₀ D (2 * C * Real.exp 1) (reader A t₀ D E) where
  measurable := reader_meas A t₀ D hE
  read := ageRead_meas X
  one_le _ _ _ := le_add_of_nonneg_left (Nat.cast_nonneg _)
  mono _ _ _ _ _ := le_rfl
  invariant I m l _ z := reader_invariant A t₀ D I m l z
  independent := (reads_independent X).comp (fun I x m => reader A t₀ D E I m x)
    (fun I => Measurable.of_eval (reader_meas A t₀ D hE I))
  tail I y hy := reader_tail A t₀ D hE I y hy

end TetrominoDeposition.Mix.Shell
