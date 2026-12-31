/- Le Chen. T:independence. Independent paths from the separate rows of marks. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Fixed
public import TetrominoDeposition.Ring.Sign.Quiet
public import TetrominoDeposition.Ring.ColourCount
public import TetrominoDeposition.Ring.RankedArray
public import TetrominoDeposition.Cell.JointRows
public import TetrominoDeposition.Cell.Regroup

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

def label (L : ℕ) [NeZero L] (n : Counts) (k : ℕ) : ℤ := (anchor (sites L n) k).val

lemma label_meas (L : ℕ) [NeZero L] : Measurable (label L) :=
  Measurable.of_eval fun k => (measurable_of_countable (fun i : ZMod L => (i.val : ℤ))).comp
    (((anchor_meas L).comp (sites_meas L)).eval (a := k))

def amount (g : Mark) : ℝ := (piece g.1).card

def partialSum (u : ℕ × (ℕ → Mark)) : ℝ :=
  ∑ j ∈ Finset.range u.1, amount (u.2 j)

def payments (p : (Time → ℕ) × (ℕ → Mark)) (t : Time) : ℝ :=
  partialSum (p.1 t,p.2)

lemma partial_meas : Measurable partialSum := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact Finset.measurable_fun_sum (Finset.range k) (f := fun j (b : ℕ → Mark) =>
    amount (b j)) fun j _ => (measurable_of_countable amount).comp (measurable_pi_apply j)

lemma payments_meas : Measurable payments :=
  Measurable.of_eval fun t =>
    partial_meas.comp (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)

/-- Up to any rank, the turns of a site use an initial segment of its row. -/
lemma quiet_rank (hL : 1 < L) (a : ℕ → ZMod L) (b : Marks)
    (hq : ∀ j, ¬ Cell.interacting (readRow (fun i => ((a i).val : ℤ)) b j))
    (x : ZMod L) (k : ℕ) :
    height (fun j => (a j, readRow (fun i => ((a i).val : ℤ)) b j)) k x =
      ∑ j ∈ Finset.range (localRank a x k), ((piece (b (x.val,j)).1).card : ℝ) := by
  induction k with
  | zero => simp [height,run,localRank]
  | succ k ih =>
    unfold height at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, run_snoc,
      Sign.quiet_launch hL (hq k), ih]
    by_cases he : a k = x
    · have hr : localRank a x (k+1) = localRank a x k + 1 := by
        simp [localRank,Finset.range_add_one,Finset.filter_insert,he]
      simp only [hr,Finset.sum_range_succ,readRow,int_earlier a k he,he,ite_true]
    · have hr : localRank a x (k+1) = localRank a x k := by
        simp [localRank,Finset.range_add_one,Finset.filter_insert,he]
      simp only [ite_eq_right he,hr,add_zero]

def rows (L : ℕ) [NeZero L] (b : Marks) (i : ZMod L) (k : ℕ) := b (i.val,k)

lemma rows_meas (L : ℕ) [NeZero L] : Measurable (rows L) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply ((i.val : ℤ), k)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] in
lemma rows_indep (h : Inputs μ P N B) (L : ℕ) [NeZero L] :
    iIndepFun (fun x ω => payments (sites L (N ω) x, rows L (B ω) x)) P := by
  have hm : iIndepFun (fun x ω => rows L (B ω) x) P := by
    refine Cell.regroup h.2.1 h.2.2.2.1 (K := fun _ : ZMod L => ℕ)
      (fun i k => ((i.val : ℤ), k)) ?_
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    have ei : i = i' := ZMod.val_injective L (Int.ofNat_inj.mp hi)
    change j = j' at hj
    subst i'
    subst j'
    rfl
  exact (Cell.join_rows ((sites_meas L).comp h.1.1) ((rows_meas L).comp h.2.1)
    (sites_independent L h.1) hm (h.2.2.1.comp (sites_meas L) (rows_meas L))).comp
      (fun _ => payments) (fun _ => payments_meas)

lemma separate (ha : Admissible L μ) (h : Inputs μ P N B) (hp : interactionMass μ = 0) :
    ∃ W : Ω → ℕ → Mark, RingMarks μ P W ∧ IndepFun N W P ∧
      iIndepFun (fun x ω t => rankedProfile t (sites L (N ω),W ω) x) P := by
  let W := fun ω => readRow (label L (N ω)) (B ω)
  obtain ⟨hw,hi⟩ := readRow_law h.1.1 (label_meas L) h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
  have hq : ∀ᵐ ω ∂P, ∀ j, ¬ Cell.interacting (W ω j) := by
    refine ae_all_iff.mpr fun j => ?_
    exact ((hw.2.2 j).ae_iff (p := fun g => ¬ Cell.interacting g)
      (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr fun g hg =>
        (catalogue g).2.mpr (mass_zero.mp hp g hg))
  refine ⟨W,hw.2,hi,(rows_indep h L).congr fun x => ?_⟩
  filter_upwards [regular_ae h.1,hq] with ω hn hω
  funext t
  dsimp only [payments,partialSum]
  rw [histogram hn t x]
  exact (quiet_rank (by have := ha.1; omega) (anchor (sites L (N ω))) (B ω) hω x _).symm

end TetrominoDeposition.Later.Basic.Columns
