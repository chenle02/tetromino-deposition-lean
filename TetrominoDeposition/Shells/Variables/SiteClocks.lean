/-
Le Chen. The ordinary decisions required to stay at one column. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Bits RecordZ)
open Graphical (Counts Time)
open scoped Classical

lemma launch_stored {n m : Counts} {b c : Bits} {i : ℤ} {t : ℝ} {e : Bool} :
    Launch (Cell.storeField (Cell.fieldOf n b),Cell.storeField (Cell.fieldOf m c)) t (i,e) ↔
      if 0 < t then Graphical.ring (Cell.stream e n b) i |t|.toNNReal
        else Graphical.ring (Cell.stream e m c) i |t|.toNNReal := by
  unfold Launch
  by_cases ht : 0 < t <;> simp [ht, Cell.storeField, Cell.fieldOf]

variable {X : AxisZ} {i : ℤ} {a b : Layer}

def atSite (X : AxisZ) (a b : Layer) (i : ℤ) : Set ℝ :=
  {t | a ≤ before t ∧ after t ≤ b ∧ ∃ e, Launch X t (i,e)}

def markAt (X : AxisZ) (i : ℤ) (t : ℝ) : Bool :=
  Classical.epsilon fun e => Launch X t (i,e)

lemma launch_unique (hx : RegularAxis X) {e f : Bool} {t : ℝ}
    (he : Launch X t (i,e)) (hf : Launch X t (i,f)) : e = f := by
  rcases hx with ⟨n,m,u,v,hn,hm,rfl⟩
  rw [launch_stored,Cell.stream_ring hn,Cell.stream_ring hm] at he hf
  split at he <;> rename_i ht
  · rw [ite_eq_left ht] at hf
    exact he.2.symm.trans hf.2
  · rw [ite_eq_right ht] at hf
    exact he.2.symm.trans hf.2

lemma atSite_finite (hx : RegularAxis X) (a b : Layer) (i : ℤ) :
    (atSite X a b i).Finite := by
  rcases hx with ⟨n,m,u,v,hn,hm,rfl⟩
  let s := (hn i).2.2.2.1 |time b|.toNNReal
  let r := (hm i).2.2.2.1 |time a|.toNNReal
  refine ((s.image (fun z : Time => (z:ℝ))).union
    (r.image (fun z : Time => -(z:ℝ)))).subset ?_
  rintro t ⟨ha,hb,e,he⟩
  rw [launch_stored,Cell.stream_ring hn,Cell.stream_ring hm] at he
  have h₁ : time a ≤ t := time_mono ha
  have h₂ : t ≤ time b := time_mono hb
  split at he <;> rename_i ht
  · refine Or.inl ⟨|t|.toNNReal,⟨Real.toNNReal_mono ?_,he.1⟩,?_⟩
    · rw [abs_of_pos ht]; exact h₂.trans (le_abs_self _)
    · dsimp only
      rw [Real.coe_toNNReal _ (abs_nonneg _),abs_of_pos ht]
  · refine Or.inr ⟨|t|.toNNReal,⟨Real.toNNReal_mono ?_,he.1⟩,?_⟩
    · rw [abs_of_nonpos (not_lt.mp ht)]
      exact (neg_le_neg h₁).trans (neg_le_abs _)
    · dsimp only
      rw [Real.coe_toNNReal _ (abs_nonneg _),abs_of_nonpos (not_lt.mp ht),neg_neg]

end TetrominoDeposition.Shells.Variables
