/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Probability of the
whole family of local tests. Adapted from Shells.Variables, modules Windows, FirstPass,
Vector, WindowTail, Threshold.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Windows

open Cell (RecordZ Copies)
open Graphical (Counts)

/-- Only the measurable part of the supply is needed in the probability estimates. -/
structure Readings (Q : Measure RecordZ) (C : ℝ) (E : Tests) : Prop where
  one : 1 ≤ C
  meas : ∀ I n k, MeasurableSet (E I n k)
  tail : ∀ I n k,
    Q.real {x | crop I x ∉ E I n k} ≤ C * Real.exp (-precision n k)

lemma ready_meas {Q C E} (he : Readings Q C E) (H : ℝ → ℝ)
    (D : ℝ) (I : Band) (n : ℕ) : MeasurableSet (ready H D I E n) := by
  apply orbit_meas
  unfold trials
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun i => ?_
  exact (he.meas I n k).preimage ((side_meas i).comp (act_meas _ _ _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

end Windows

section FirstPass

open Cell (RecordZ)
open scoped Classical

lemma reader_meas {Q C E} (he : Readings Q C E) (H : ℝ → ℝ)
    (D : ℝ) (I : Band) (j : ℕ) : Measurable (reader H E D I j) := by
  have hm : Measurable (ticket H E D I) := least_meas (p := fun x n =>
    x ∈ ready H D I E n) (fun n => ready_meas he H D I n)
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ) + 1)).comp hm

end FirstPass

section Vector

open Cell (Copies)
open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

theorem reader_local (h : MarkedClocks α P N B) {C E}
    (he : Readings (P.map (Cell.stored N B)) C E) (H : ℝ → ℝ) :
    LocalTests H (pairLaw (P.map (Cell.stored N B))) (reader H E) := by
  have hv (D : ℝ) (I : Band) (j : ℕ) : Measurable (value (reader H E) D I j) :=
    (reader_meas he H D I j).comp (band_meas I)
  refine ⟨fun D _ => reader_meas he H D,fun D _ => hv D, ?_, ?_,
    fun D _ I j l _ => reader_invariant _ _ D I j l,?_,fun D _ => split_at_face (hv D)⟩
  · intro D _ I j z
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · intro D _ I z a b hab
    exact le_rfl
  · intro D _
    exact (bands_independent h).comp (fun I x j => reader H E D I j x)
      (fun I => Measurable.of_eval (reader_meas he H D I))

end Vector

section WindowTail

open Cell (Copies)
open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- The constant in the tail has no dependence on the width D, shell,
radius, or number of exchanges in a word. -/
theorem ready_tail (h : MarkedClocks α P N B)
    {C E} (he : Readings (P.map (Cell.stored N B)) C E) (H : ℝ → ℝ)
    (D : ℝ) (I : Band) (n : ℕ) :
    (pairLaw (P.map (Cell.stored N B))).real {z | readBand I z ∉ ready H D I E n}
      ≤ 2 * (C * Real.exp (-((n:ℝ)+1))) := by
  have := Cell.stored_prob h
  let Q := P.map (Cell.stored N B)
  let T := fun (k : ℕ) (s : Signature k × Bool) =>
    {z : Copies | side s.2 (act H D I (representative I k s.1) (readBand I z)) ∉ E I n k}
  have hs : {z | readBand I z ∉ ready H D I E n} ⊆ ⋃ k, ⋃ s, T k s := by
    intro z hz
    by_contra hn
    refine hz ⟨[], ?_⟩
    intro k s i
    by_contra hn'
    exact hn (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨(s,i),hn'⟩⟩)
  have hC : 0 ≤ C := zero_le_one.trans he.one
  refine (measureReal_mono hs).trans (geometric_union (by positivity) ?_)
  intro k
  rw [← price_signatures]
  refine (measureReal_iUnion_fintype_le (T k)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun s _ => ?_
  have eq := selected_law h H D I (representative I k s.1) s.2
  have heq : (pairLaw Q).real (T k s) = (Q.map (crop I)).real (E I n k)ᶜ :=
    eq.measureReal_preimage (he.meas I n k).compl.nullMeasurableSet
  rw [heq, measureReal_def, Measure.map_apply (crop_meas _) (he.meas I n k).compl]
  exact he.tail I n k

end WindowTail

section Threshold

open Cell (Copies)
open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}
  {C : ℝ} {E : Tests}

lemma reader_exponential (h : MarkedClocks α P N B)
    (he : Readings (P.map (Cell.stored N B)) C E) (H : ℝ → ℝ) :
    Exponential (pairLaw (P.map (Cell.stored N B))) (reader H E) := by
  have := Cell.stored_prob h
  have hC : 0 < C := zero_lt_one.trans_le he.one
  refine ⟨2*C * Real.exp 1,1,by positivity,one_pos,?_⟩
  intro D _ I y hy
  let n := ⌊y⌋₊ - 1
  have hn : (n:ℝ)+1 = ⌊y⌋₊ := by
    rw [show n = ⌊y⌋₊ - 1 from rfl, Nat.cast_sub (Nat.floor_pos.mpr hy)]
    simp
  have hs : {z | ∃ j, y < value (reader H E) D I j z} ⊆
      {z | readBand I z ∉ ready H D I E n} := by
    rintro z ⟨j,hj⟩ hz
    have hl : ticket H E D I (readBand I z) ≤ n :=
      least_le (p := fun k => readBand I z ∈ ready H D I E k) hz
    apply hj.not_ge
    exact (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hl) 1).trans
      (hn.le.trans (Nat.floor_le (by linarith)))
  apply ((measureReal_mono hs).trans (ready_tail h he H D I n)).trans
  rw [← mul_assoc, mul_assoc (2*C), ← Real.exp_add, hn]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one y]))
    (by positivity)

lemma pass_ae (h : MarkedClocks α P N B)
    (he : Readings (P.map (Cell.stored N B)) C E) (H : ℝ → ℝ) (D : ℝ) :
    ∀ᵐ z ∂pairLaw (P.map (Cell.stored N B)), Pass H D E z := by
  have := Cell.stored_prob h
  let M := pairLaw (P.map (Cell.stored N B))
  unfold Pass
  rw [ae_all_iff]
  intro I
  have hs : ∀ᵐ z ∂M, ∃ n, readBand I z ∈ ready H D I E n := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
    have hl := (ht'.const_mul C).const_mul (2:ℝ)
    simp only [mul_zero] at hl
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    refine (measureReal_mono ?_).trans (ready_tail h he H D I n)
    exact fun z hz h' => hz ⟨n,h'⟩
  filter_upwards [hs] with z hz
  exact least_spec (p := fun n => readBand I z ∈ ready H D I E n) hz

theorem reader_probability (h : MarkedClocks α P N B)
    (he : Readings (P.map (Cell.stored N B)) C E) (H : ℝ → ℝ)
    {ρ d e : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hde : d < e) :
    let M := pairLaw (P.map (Cell.stored N B))
    let U := reader H E
    LocalTests H M U ∧ Exponential M U ∧ Rare M U ρ ∧ Frequency M U ρ d e := by
  have := Cell.stored_prob h
  have hl := reader_local h he H
  have hx := reader_exponential h he H
  exact ⟨hl,hx,probability_bounds hl hx hρ hd hde⟩

end Threshold

end TetrominoDeposition.Shells.Variables.BarSwap
