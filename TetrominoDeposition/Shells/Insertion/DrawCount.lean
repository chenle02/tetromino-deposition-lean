/-
Le Chen. S6 insertion. Count increments add exactly under a fresh local merge. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawPlan
public import TetrominoDeposition.Shells.Insertion.SplitCount
public import TetrominoDeposition.Shells.Insertion.SplitMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

open Split (dir selected inc_count)
open Graphical (Time)

lemma selected_finite (o : Origin) (d : Code) (e : Bool) (z : Tag) (s : Time) :
    (selected o d e z s).Finite := by
  refine ((times_finite d).image (o.1 + ·)).subset ?_
  exact fun t ht => ⟨t-o.1,⟨_,ht.2⟩,add_sub_cancel _ _⟩

lemma inc_joined {b : Band} {x d : Code} (hx : Proper b x) (hd : Fresh b x d)
    (o : Origin) (e : Bool) (z : Tag) (s : Time) :
    increment o (fuse b x d) e z s =
      increment o x e z s + increment o d e z s := by
  have hy := fuse_merged hx hd
  have he : selected o (fuse b x d) e z s = selected o x e z s ∪ selected o d e z s := by
    ext t
    simp only [selected,mem_ofPred_eq,Added,hy.2.2,mem_union,and_or_left]
  have hn : Disjoint (selected o x e z s) (selected o d e z s) :=
    disjoint_left.mpr fun _ h₁ h₂ => hd.2.2 _ _ _ h₁.2 h₂.2
  rw [inc_count hy.1,he,ncard_union_eq hn (selected_finite ..) (selected_finite ..),
    Nat.cast_add,inc_count hx,inc_count hd.1]

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

def restore (o : I → Origin) (J : Finset I) (w : AxisZ × (↥J → Code)) : AxisZ :=
  update (fun i : ↥J => o i) Finset.univ w.1 w.2

lemma restore_meas (o : I → Origin) (J : Finset I) : Measurable (restore o J) :=
  (update_meas Finset.univ).comp measurable_prodMk_left

lemma restore_eq (o : I → Origin) (J : Finset I) (X : AxisZ) (d : I → Code) :
    restore o J (X,fun i => d i) = update o J X d := by
  have he (e : Bool) (z : Tag) (s : Time) :=
    Finset.sum_coe_sort J (fun i => increment (o i) (d i) e z s)
  simp only [restore,update,he]

lemma restore_input (read : Reader) (r : I → Request) (o : I → Origin)
    (J : Finset I) (X : AxisZ) :
    restore o J (residual read r o J X,fun i => read (r i).band (o i) X) = X := by
  rw [restore_eq o J _ (fun i => read (r i).band (o i) X)]
  simp [residual,update]

end TetrominoDeposition.Shells.Insertion
