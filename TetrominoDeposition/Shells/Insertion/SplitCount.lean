/-
Le Chen. S6 insertion. The count removed in one marked box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitSide
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

variable {b : Band} {d : Code} {o : Origin} {read : Reader} {X : AxisZ}

lemma added_read (he : Extraction read) (hb : 0 < b.span) (hx : RegularAxis X)
    (o : Origin) (t : ℝ) (z : Tag) :
    Added o (read b o X) t z ↔ Inside b o t z.1 ∧ Launch X t z := by
  rw [Added,((he b hb).2 o X hx).2.1,Inside]
  simp only [mem_Ioo,add_sub_cancel,sub_pos]
  have hh : t-o.1 < b.span ↔ t < o.1+b.span := by constructor <;> intro h <;> linarith
  simp only [hh,and_assoc]

def selected (o : Origin) (d : Code) (e : Bool) (z : Tag) (s : Time) : Set ℝ :=
  {t | (0 < dir e t ∧ dir e t ≤ (s:ℝ)) ∧ Added o d t z}

lemma inc_count (hd : Proper b d) (o : Origin) (e : Bool) (z : Tag) (s : Time) :
    increment o d e z s = ((selected o d e z s).ncard : ℤ) := by
  let f (i : ℕ) := o.1 + (d.2 i).1
  let K := (Finset.range d.1).filter fun i =>
    (o.2 + (d.2 i).2.1,(d.2 i).2.2) = z ∧
      if e then 0 < f i ∧ f i ≤ (s:ℝ) else 0 < -f i ∧ -f i ≤ (s:ℝ)
  have hk (i : ℕ) : i ∈ K ↔ i < d.1 ∧ (o.2 + (d.2 i).2.1,(d.2 i).2.2) = z ∧
      (0 < dir e (f i) ∧ dir e (f i) ≤ (s:ℝ)) := by
    cases e <;> simp [K,dir]
  have hi : InjOn f (K : Set ℕ) := by
    intro i a j b' h
    have he : (d.2 i).1 = (d.2 j).1 := add_left_cancel h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact ((hd.2.1 _ _ h' ((hk j).mp b').1).ne he).elim
    · exact h'
    · exact ((hd.2.1 _ _ h' ((hk i).mp a).1).ne he.symm).elim
  have he : selected o d e z s = f '' (K : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨ht,i,h,hz⟩
      have hf : f i = t := by simp [f,hz]
      refine ⟨i,(hk i).mpr ⟨h,?_,?_⟩,hf⟩
      · simp [hz]
      · rw [hf]
        exact ht
    · rintro ⟨i,h,rfl⟩
      obtain ⟨h₁,h₂,h₃⟩ := (hk i).mp h
      refine ⟨h₃,i,h₁,?_⟩
      rw [← h₂]
      simp [f]
  change (K.card : ℤ) = _
  rw [he,hi.ncard_image,ncard_coe_finset]

end Split

end TetrominoDeposition.Shells.Insertion
