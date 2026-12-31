/-
Le Chen. S6 insertion. The two prefix cuts on each time half. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitSide
public import TetrominoDeposition.Shells.Selected.PatchParity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

open Selected (PatchCut patchFlip)

def cut (b : Band) (o : Origin) (u : ℝ) : PatchCut :=
  fun i => if i-o.2 ∈ b.sites then u.toNNReal else 0

def cuts (b : Band) (o : Origin) (e : Bool) : List PatchCut :=
  [cut b o (if e then o.1 else -(o.1+b.span)),
   cut b o (if e then o.1+b.span else -o.1)]

private lemma double_flip (b : Band) (o : Origin) {u v t : ℝ} (hu : u ≤ v)
    (ht : 0 < t) (i : ℤ) :
    patchFlip t.toNNReal i [cut b o u,cut b o v] ↔
      (u < t ∧ t ≤ v) ∧ i-o.2 ∈ b.sites := by
  by_cases hi : i-o.2 ∈ b.sites
  · simp only [patchFlip,cut,ite_eq_left hi,Real.toNNReal_le_toNNReal_iff_of_pos ht,
      and_iff_left hi]
    by_cases hh : t ≤ u
    · simp [hh,hh.trans hu,hh.not_gt]
    · by_cases hv : t ≤ v <;> simp [hh,hv,lt_of_not_ge hh]
  · simp [patchFlip,cut,hi,(Real.toNNReal_pos.mpr ht).not_ge]

lemma flip_iff {b : Band} {o : Origin} {t : ℝ} {e : Bool} (hb : 0 < b.span)
    (ht : 0 < dir e t) (hl : t ≠ o.1) (hr : t ≠ o.1+b.span) (i : ℤ) :
    patchFlip (dir e t).toNNReal i (cuts b o e) ↔ Inside b o t i := by
  have hh : o.1 ≤ o.1+b.span := le_add_of_nonneg_right hb.le
  cases e
  · change 0 < -t at ht
    simp only [cuts,dir,Bool.false_eq_true,ite_false,Inside,mem_Ioo]
    rw [double_flip b o (neg_le_neg hh) ht,neg_lt_neg_iff,neg_le_neg_iff]
    exact ⟨fun ⟨⟨a,c⟩,d⟩ => ⟨⟨c.lt_of_ne hl.symm,a⟩,d⟩,
      fun ⟨⟨a,c⟩,d⟩ => ⟨⟨c,a.le⟩,d⟩⟩
  · change 0 < t at ht
    simp only [cuts,dir,ite_true,Inside,mem_Ioo]
    rw [double_flip b o hh ht]
    exact ⟨fun ⟨⟨a,c⟩,d⟩ => ⟨⟨a,c.lt_of_ne hr⟩,d⟩,
      fun ⟨⟨a,c⟩,d⟩ => ⟨⟨a,c.le⟩,d⟩⟩

end Split

end TetrominoDeposition.Shells.Insertion
