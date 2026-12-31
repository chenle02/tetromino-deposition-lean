/-
Le Chen. Square V.3, measurable choice at the least available integer budget. Book, Chapter
20. Adapted from Shells.Interior.BandSelect and Graphical.Selection.
-/
module

public import TetrominoDeposition.Sh.PanelBands.SelectRows

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.PanelBands

open Graphical Anchor AnchorPanel

namespace Select

variable {a b v d : ℝ} {J : Set ℤ} {n m : Counts}

abbrev Offer := ℕ × Row

def orderKey (u : Offer) : ℕ ×ₗ ℕ :=
  toLex (u.1,(Countable.exists_injective_nat Row).choose u.2)

lemma key_injective : Function.Injective orderKey := by
  intro u w h
  have he := toLex_inj.mp h
  exact Prod.ext (congrArg (@Prod.fst ℕ ℕ) he)
    ((Countable.exists_injective_nat Row).choose_spec (congrArg (@Prod.snd ℕ ℕ) he))

def eligible (a b v d : ℝ) (J : Set ℤ) (n : Counts) (u : Offer) : Prop :=
  tested a b v d J n u.2 ∧ total u.2 < u.1

def first (a b v d : ℝ) (J : Set ℤ) (n : Counts) (u : Offer) : Prop :=
  eligible a b v d J n u ∧ ∀ w, eligible a b v d J n w → orderKey u ≤ orderKey w

lemma first_meas (a b v d : ℝ) (J : Set ℤ) (u : Offer) :
    MeasurableSet {n | first a b v d J n u} := by
  have hm (w : Offer) : MeasurableSet {n | eligible a b v d J n w} :=
    (tested_meas _ _ _ _ _ _).inter (test_const _)
  exact (hm u).inter (test_forall fun w => test_imp (hm w) (test_const (orderKey u ≤ orderKey w)))

lemma first_local (ha : a < b) (hb : b ≤ 0) (hm : regular m) (hn : regular n)
    (he : ∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u)) :
    first a b v d J m = first a b v d J n := by
  funext u
  simp only [first,eligible,tested_local ha hb hm hn he]

lemma first_exists (hn : regular n) (hJ : J.Finite) (a b v d : ℝ) :
    ∃ u, uniqueAt (first a b v d J n) u := by
  let E := {u | eligible a b v d J n u}
  have he : E.Nonempty := by
    obtain ⟨r,hr⟩ := tested_exists hn hJ a b v d
    obtain ⟨k,hk⟩ := exists_nat_gt (total r)
    exact ⟨(k,r),hr,hk⟩
  obtain ⟨_,⟨u,hu,rfl⟩,hmin⟩ := WellFounded.has_min wellFounded_lt (orderKey '' E) (he.image _)
  have h : first a b v d J n u :=
    ⟨hu,fun w hw => not_lt.mp (hmin _ ⟨w,hw,rfl⟩)⟩
  exact ⟨u,h,fun w hw => key_injective (le_antisymm (hw.2 u hu) (h.2 w hw.1))⟩

def reader (a b v d : ℝ) (J : Set ℤ) (n : Counts) : Weights :=
  Graphical.pick (first a b v d J n) (fun u => readRow a b J n u.2) (0,fun _ => (0,false,0,0))

lemma reader_spec (hn : regular n) (hb : b ≤ 0) (hJ : J.Finite) (v d : ℝ) :
    Covers n a b v d J (reader a b v d J n) ∧
    ∀ k : ℕ, Light a b v d J (axis n) k → mass (reader a b v d J n) ≤ k := by
  obtain ⟨u,hu⟩ := first_exists hn hJ a b v d
  rw [reader,pick_eq _ _ hu]
  refine ⟨readRow_covers hn hb hJ hu.1.1.1,fun k hk => ?_⟩
  obtain ⟨r,hr⟩ := tested_of_light hn hJ hk
  have he := hu.1.2 (k,r) hr
  have hl : u.1 ≤ k := Prod.Lex.monotone_fst _ _ he
  rw [readRow_mass]
  exact hu.1.1.2.le.trans (Nat.cast_le.mpr hl)

end Select

open Select

/-- One local reader covers all cheap confined paths. The same choice
respects every integer budget for which a fractional cover exists. -/
lemma selection {a b v d : ℝ} {J : Set ℤ} (ha : a < b) (hb : b ≤ 0) (hJ : J.Finite) :
    ∃ F : Counts → Weights, Measurable F ∧
      (∀ m n, good m → good n →
        (∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u)) →
        F m = F n) ∧
      (∀ n, good n → Covers n a b v d J (F n)) ∧
      ∀ n, good n → ∀ k : ℕ, Light a b v d J (Anchor.axis n) k → mass (F n) ≤ k := by
  refine ⟨reader a b v d J,?_,?_,fun n hn => (reader_spec hn.1 hb hJ v d).1,
    fun n hn => (reader_spec hn.1 hb hJ v d).2⟩
  · exact measurable_pick (p := first a b v d J) (f := fun n u => readRow a b J n u.2)
      (first_meas _ _ _ _ _) (fun _ => readRow_meas _ _ _ _) measurable_const
  · intro m n hm hn he
    simp only [reader,first_local ha hb hm.1 hn.1 he,readRow_local hm.1 hn.1 hb he]

end TetrominoDeposition.Sh.PanelBands
