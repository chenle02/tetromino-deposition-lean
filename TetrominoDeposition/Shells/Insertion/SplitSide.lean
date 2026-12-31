/-
Le Chen. S6 insertion. Count signed launch times on a regular half. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Support
public import TetrominoDeposition.Shells.Diameter.ReadOccurrence
public import TetrominoDeposition.Shells.Selected.PatchDef
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

open Graphical (arrival arrival_horizon arrival_spec arrival_of_ring)

def side (X : AxisZ) (e : Bool) : RecordZ := if e then X.1 else X.2

def dir (e : Bool) (t : ℝ) : ℝ := if e then t else -t

lemma dir_twice (e : Bool) : Involutive (dir e) := by
  intro t
  cases e <;> simp [dir]

lemma launch_side {e : Bool} {t : ℝ} (ht : 0 < dir e t) (X : AxisZ) (z : Tag) :
    Launch X t z ↔ Selected.HalfJump (side X e) (dir e t).toNNReal z := by
  cases e
  · change 0 < -t at ht
    have h := neg_pos.mp ht
    simp only [Launch,ite_eq_right h.not_gt,abs_of_neg h,Selected.HalfJump,side,dir,
      Bool.false_eq_true,ite_false]
  · change 0 < t at ht
    simp only [Launch,ite_eq_left ht,abs_of_pos ht,Selected.HalfJump,side,dir,ite_true]

def times (X : AxisZ) (e : Bool) (z : Tag) (s : Time) : Set ℝ :=
  {t | (0 < dir e t ∧ dir e t ≤ (s:ℝ)) ∧ Launch X t z}

lemma side_count {X : AxisZ} (hx : RegularAxis X) (e : Bool) (z : Tag) (s : Time) :
    (times X e z s).Finite ∧ side X e z s = ((times X e z s).ncard : ℤ) := by
  let n := Diameter.streams e z.2 X
  have hn : Graphical.regular n := Diameter.streams_regular hx e z.2
  let K := Finset.range (n z.1 s)
  let f := fun k => dir e (arrival n z.1 s k : ℝ)
  have hi : InjOn f (K : Set ℕ) := by
    intro i h j h' he
    have hi := (arrival_spec (a := z.1) (t := s) hn (Finset.mem_range.mp h)).2
    have hj := (arrival_spec (a := z.1) (t := s) hn (Finset.mem_range.mp h')).2
    have hq : arrival n z.1 s i = arrival n z.1 s j :=
      NNReal.eq ((dir_twice e).injective he)
    exact hi.symm.trans ((congrArg (leftLim (n z.1)) hq).trans hj)
  have he : times X e z s = f '' (K : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨⟨ht,hu⟩,hl⟩
      have hr := (launch_side ht X z).mp hl
      obtain ⟨hk,hk'⟩ := arrival_of_ring (a := z.1) (s := (dir e t).toNNReal)
        (t := s) hn hr (Real.toNNReal_le_iff_le_coe.mpr hu)
      refine ⟨_,Finset.mem_range.mpr hk,?_⟩
      unfold f
      rw [hk',Real.coe_toNNReal _ ht.le,dir_twice e t]
    · rintro ⟨k,hk,rfl⟩
      have hr := (arrival_spec (a := z.1) (t := s) hn (Finset.mem_range.mp hk)).1
      have hf : dir e (f k) = (arrival n z.1 s k : ℝ) := dir_twice e _
      have ht : 0 < dir e (f k) := by rw [hf]; exact hr.1
      refine ⟨⟨ht,hf.le.trans (show (arrival n z.1 s k : ℝ) ≤ s from arrival_horizon n z.1 s k)⟩,
        (launch_side ht X z).mpr ?_⟩
      rw [hf,Real.toNNReal_coe]
      exact hr
  rw [he,hi.ncard_image,ncard_coe_finset]
  refine ⟨K.finite_toSet.image _,?_⟩
  rw [show K.card = n z.1 s from Finset.card_range _]
  have hg : Selected.GoodHalf (side X e) := by
    obtain ⟨p,m,b,c,h₁,h₂,rfl⟩ := hx
    cases e
    · exact ⟨m,c,h₂,rfl⟩
    · exact ⟨p,b,h₁,rfl⟩
  exact (congrFun (congrFun hg.toNat z) s).symm

end Split

end TetrominoDeposition.Shells.Insertion
