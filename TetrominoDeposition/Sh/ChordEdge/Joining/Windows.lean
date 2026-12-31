/-
Le Chen. P:sh-chord B2. Measurability and consistency of the windows at successive cuts.
Adapted from Cell/Edge/JoinChain. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Edge (meas_dep meas_dep_set mp_integral mp_lintegral slice_bound)

/-! ### Shifts in time and space, truncation -/

section Shifts

variable (k : Kit) (v0 : ℝ) (typ : ℕ → Bool)

lemma blk_late (n : ℕ) : ∀ (a b : Time) (y : ℤ) (f : Film),
    k.blk v0 typ n b y (late a f) = k.blk v0 typ n (a + b) y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b y f
    simp only [Kit.blk, ih a (b + k.l), excerpt_late, add_assoc]

lemma blkGood_late (n : ℕ) : ∀ (a b : Time) (y : ℤ) (f : Film),
    k.blkGood v0 typ n b y (late a f) ↔ k.blkGood v0 typ n (a + b) y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b y f
    simp only [Kit.blkGood, ih a (b + k.l), blk_late, excerpt_late, add_assoc]

lemma blk_roll (n : ℕ) : ∀ (a : Time) (y : ℤ) (f : Film),
    k.blk v0 typ n a y f = k.blk v0 typ n a 0 (roll (-y) f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a y f
    simp only [Kit.blk]
    rw [← ih (a + k.l) y f, excerpt_roll, roll_sum]
    have e : -(0 + (k.blk v0 typ n (a + k.l) y f).1) + -y =
        -(y + (k.blk v0 typ n (a + k.l) y f).1) := by ring
    rw [e]

lemma blkGood_roll (n : ℕ) : ∀ (a : Time) (y : ℤ) (f : Film),
    k.blkGood v0 typ n a y f ↔ k.blkGood v0 typ n a 0 (roll (-y) f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a y f
    simp only [Kit.blkGood]
    rw [← ih (a + k.l) y f, ← blk_roll, excerpt_roll, roll_sum]
    have e : -(0 + (k.blk v0 typ n (a + k.l) y f).1) + -y =
        -(y + (k.blk v0 typ n (a + k.l) y f).1) := by ring
    rw [e]

lemma blk_early (n : ℕ) : ∀ (a L : Time) (y : ℤ) (f : Film), a + n • k.l ≤ L →
    k.blk v0 typ n a y (early L f) = k.blk v0 typ n a y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a L y f h
    have h1 : a + k.l + n • k.l ≤ L := by rwa [add_assoc, ← succ_nsmul']
    have h2 : a + k.l ≤ L := le_trans le_self_add h1
    simp only [Kit.blk, ih (a + k.l) L y f h1, excerpt_early h2]

lemma blkGood_early (n : ℕ) : ∀ (a L : Time) (y : ℤ) (f : Film), a + n • k.l ≤ L →
    (k.blkGood v0 typ n a y (early L f) ↔ k.blkGood v0 typ n a y f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a L y f h
    have h1 : a + k.l + n • k.l ≤ L := by rwa [add_assoc, ← succ_nsmul']
    have h2 : a + k.l ≤ L := le_trans le_self_add h1
    simp only [Kit.blkGood, ih (a + k.l) L y f h1, blk_early k v0 typ n (a + k.l) L y f h1,
      excerpt_early h2]

lemma pc_late (P : Plan) (m : ℕ) : ∀ (a b : Time) (f : Film),
    P.pc m b (late a f) = P.pc m (a + b) f := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro a b f
    simp only [Plan.pc, ih a (b + P.dur m), blk_late, add_assoc]

lemma pcGood_late (P : Plan) (m : ℕ) : ∀ (a b : Time) (f : Film),
    P.pcGood m b (late a f) ↔ P.pcGood m (a + b) f := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro a b f
    simp only [Plan.pcGood, ih a (b + P.dur m), pc_late, blkGood_late, add_assoc]

end Shifts

/-! ### Measurability -/

section Meas

variable (k : Kit) (v0 : ℝ) (typ : ℕ → Bool)

lemma kit_goodSet_meas (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b)) (b : Bool) :
    MeasurableSet (k.goodSet b) := by
  have e : k.goodSet b = ⋃ x : ℤ, ⋃ q : ℤ,
      (k.ch b ⁻¹' {x} ∩ k.wt b ⁻¹' {q}) ∩ {g : Film | probe (initialWindow k.l) x 0 q (tape g)} := by
    ext w
    simp only [Kit.goodSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨x, q, ⟨hx, hq⟩, h⟩ => hx ▸ hq ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun q =>
    ((hch b (measurableSet_singleton x)).inter (hwt b (measurableSet_singleton q))).inter
      (probe_film_meas _ _ _ _)

lemma sf_meas (hwt : ∀ b, Measurable (k.wt b)) (b : Bool) : Measurable (k.sf v0 b) :=
  (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hwt b))).max
    measurable_const

variable (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b))
include hch hwt

lemma blk_meas (n : ℕ) : ∀ (a : Time) (y : ℤ),
    Measurable (fun f => (k.blk v0 typ n a y f).1) ∧ Measurable (fun f => (k.blk v0 typ n a y f).2) ∧
      MeasurableSet {f | k.blkGood v0 typ n a y f} := by
  induction n with
  | zero => intros; simp [Kit.blk, Kit.blkGood]
  | succ n ih =>
    intro a y
    obtain ⟨h1, h2, h3⟩ := ih (a + k.l) y
    have hw : Measurable fun f => roll (-(y + (k.blk v0 typ n (a + k.l) y f).1)) (excerpt a k.l f) :=
      meas_dep (K := fun f => -(y + (k.blk v0 typ n (a + k.l) y f).1))
        ((measurable_of_countable (fun z : ℤ => -(y + z))).comp h1)
        (F := fun z f => roll z (excerpt a k.l f)) fun z => (roll_meas z).comp (Boxes.excerpt_meas _ _)
    refine ⟨?_, ?_, ?_⟩
    · exact h1.add ((hch _).comp hw)
    · exact h2.add ((sf_meas k v0 hwt _).comp hw)
    · exact h3.inter (hw (kit_goodSet_meas k hch hwt _))

end Meas

section PlanMeas

variable (P : Plan) (hch : ∀ i b, Measurable ((P.kit i).ch b))
  (hwt : ∀ i b, Measurable ((P.kit i).wt b))
include hch hwt

lemma pc_meas (m : ℕ) : ∀ a : Time,
    Measurable (fun f => (P.pc m a f).1) ∧ Measurable (fun f => (P.pc m a f).2) ∧
      MeasurableSet {f | P.pcGood m a f} := by
  induction m with
  | zero => intros; simp [Plan.pc, Plan.pcGood]
  | succ m ih =>
    intro a
    obtain ⟨h1, h2, h3⟩ := ih (a + P.dur m)
    set K := fun f => (P.pc m (a + P.dur m) f).1
    have hb := fun z : ℤ => blk_meas (P.kit m) P.v0 (P.typ m (P.x - z)) (hch m) (hwt m) (P.nn m) a z
    refine ⟨?_, ?_, ?_⟩
    · exact h1.add (meas_dep (K := K) h1
        (F := fun z f => ((P.kit m).blk P.v0 (P.typ m (P.x - z)) (P.nn m) a z f).1)
        fun z => (hb z).1)
    · exact h2.add (meas_dep (K := K) h1
        (F := fun z f => ((P.kit m).blk P.v0 (P.typ m (P.x - z)) (P.nn m) a z f).2)
        fun z => (hb z).2.1)
    · exact h3.inter (meas_dep_set (K := K) h1
        (S := fun z => {f | (P.kit m).blkGood P.v0 (P.typ m (P.x - z)) (P.nn m) a z f})
        fun z => (hb z).2.2)

end PlanMeas

end TetrominoDeposition.Sh.ChordEdge.Joining
