/-
Le Chen. S6 insertion. Compatibility leaves the rest of the records unchanged. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitMeas
public import TetrominoDeposition.Shells.Insertion.SplitExterior

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

variable {I : Type} {read : Reader} {r : I → Request} {o : I → Origin}
  {J : Finset I} {X Y Z : AxisZ}

lemma Exchange.other {i j : I} (h : Exchange (r i).band (o i) X Y Z)
    (he : Extraction read) (hb : ∀ k, 0 < (r k).band.span)
    (hc : Compatible r o J) (hi : i ∈ J) (hj : j ∈ J) (hne : j ≠ i)
    (hx : RegularAxis X) (hz : RegularAxis Z) :
    read (r j).band (o j) Z = read (r j).band (o j) X :=
  read_eq he (hb j) hz hx fun t z ht =>
    (h t z).2 (hc j hj i hi hne t z.1 ht)

lemma residual_side (X : AxisZ) (e : Bool) (z : Tag) (s : Time) :
    side (residual read r o J X) e z s =
      side X e z s - ∑ i ∈ J, increment (o i) (read (r i).band (o i) X) e z s := by
  cases e <;> simp [side,residual,Insertion.update]

lemma Exchange.rest {i : I} (h : Exchange (r i).band (o i) X Y Z)
    (he : Extraction read) (hb : ∀ k, 0 < (r k).band.span)
    (hc : Compatible r o J) (hi : i ∈ J) (hx : RegularAxis X) (hz : RegularAxis Z) :
    residual read r o J Z = residual read r o J X := by
  classical
  have hf (e : Bool) (z : Tag) (s : Time) :
      side (residual read r o J Z) e z s = side (residual read r o J X) e z s := by
    let f (U : AxisZ) (k : I) := increment (o k) (read (r k).band (o k) U) e z s
    have hh : ∑ k ∈ J.erase i, f Z k = ∑ k ∈ J.erase i, f X k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
      unfold f
      rw [h.other he hb hc hi hk hne hx hz]
    rw [residual_side,residual_side,← Finset.add_sum_erase J (f Z) hi,
      ← Finset.add_sum_erase J (f X) hi,← sub_sub,← sub_sub,hh]
    exact congrArg (fun c => c - ∑ k ∈ J.erase i, f X k) (h.count he (hb i) hx hz e z s)
  exact Prod.ext (funext fun z => funext (hf true z)) (funext fun z => funext (hf false z))

end Split

end TetrominoDeposition.Shells.Insertion
