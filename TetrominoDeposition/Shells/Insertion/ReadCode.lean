/-
Le Chen. S6 insertion. Canonical codes of finite, time-simple marked configurations. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Points
public import TetrominoDeposition.Graphical.Selection
import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Graphical (test_const test_forall test_imp)

lemma proper_empty (b : Band) : Proper b emptyCode := by
  simp [Proper,emptyCode]

lemma read_point_meas (i : ℕ) : Measurable (fun x : Code => x.2 i) := measurable_snd.eval

lemma proper_meas (b : Band) : MeasurableSet {x | Proper b x} := by
  have h₁ : MeasurableSet {x : Code | ∀ i < x.1,
      (x.2 i).1 ∈ Ioo (0:ℝ) b.span ∧ (x.2 i).2.1 ∈ b.sites} :=
    test_forall fun i => test_imp (measurableSet_lt measurable_const measurable_fst)
      ((measurableSet_Ioo.preimage (read_point_meas i).fst).inter
        ((Set.to_countable (b.sites : Set ℤ)).measurableSet.preimage (read_point_meas i).snd.fst))
  have h₂ : MeasurableSet {x : Code | ∀ i j, i < j → j < x.1 → (x.2 i).1 < (x.2 j).1} :=
    test_forall fun i => test_forall fun j => test_imp (test_const (i < j))
      (test_imp (measurableSet_lt measurable_const measurable_fst)
        (measurableSet_lt (read_point_meas i).fst (read_point_meas j).fst))
  exact h₁.inter (h₂.inter (test_forall fun i =>
    test_imp (measurableSet_le measurable_fst measurable_const)
      (measurableSet_eq_fun (read_point_meas i) measurable_const)))

lemma code_exists (b : Band) (P : ℝ → Tag → Prop) (hf : {t | ∃ z, P t z}.Finite)
    (hu : ∀ t z w, P t z → P t w → z = w)
    (hi : ∀ t z, P t z → t ∈ Ioo 0 b.span ∧ z.1 ∈ b.sites) :
    ∃ d, Proper b d ∧ ∀ t z, Holds d t z ↔ P t z := by
  let L := hf.toFinset
  let τ := L.orderEmbOfFin rfl
  have hτ (i : Fin L.card) : ∃ z, P (τ i) z :=
    hf.mem_toFinset.mp (L.orderEmbOfFin_mem rfl i)
  let h (i : Fin L.card) := Classical.choose (hτ i)
  have hh (i : Fin L.card) : P (τ i) (h i) := Classical.choose_spec (hτ i)
  let d : Code := (L.card,fun i => if a : i < L.card then
    (τ ⟨i,a⟩,h ⟨i,a⟩) else (0,0,false))
  have hd (i : ℕ) (a : i < L.card) : d.2 i = (τ ⟨i,a⟩,h ⟨i,a⟩) := dite_eq_left a
  refine ⟨d,⟨?_,?_,?_⟩,?_⟩
  · intro i a
    rw [hd i a]
    exact hi _ _ (hh _)
  · intro i j hij hj
    rw [hd i (hij.trans hj),hd j hj]
    exact τ.strictMono (show (⟨i,hij.trans hj⟩ : Fin L.card) < ⟨j,hj⟩ from hij)
  · exact fun _ a => dite_eq_right (not_lt.mpr a)
  · intro t z
    constructor
    · rintro ⟨i,a,he⟩
      rw [hd i a] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hh _
    · intro hp
      have hmem : t ∈ Set.range τ := by
        rw [show Set.range τ = (L : Set ℝ) from L.range_orderEmbOfFin rfl]
        exact hf.mem_toFinset.mpr ⟨z,hp⟩
      obtain ⟨i,rfl⟩ := hmem
      exact ⟨i,i.isLt,(hd i i.isLt).trans (Prod.ext rfl (hu _ _ _ (hh i) hp))⟩

end TetrominoDeposition.Shells.Insertion
