/-
Le Chen. A single temporal half and a pair without simultaneous launches. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Ordinary
public import TetrominoDeposition.Cell.HalfSwapLaw
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)
open Cell (Tag RecordZ AxisZ)

def HalfJump (x : RecordZ) (t : Time) (z : Tag) : Prop :=
  ring (fun i u => (x (i,z.2) u).toNat) z.1 t

def GoodHalf (x : RecordZ) : Prop :=
  ∃ n b, regular n ∧ x = Cell.storeField (Cell.fieldOf n b)

def SafePair (x y : RecordZ) : Prop :=
  GoodHalf x ∧ GoodHalf y ∧ ∀ t z w, HalfJump x t z → ¬ HalfJump y t w

def patchHorizon (b : ℤ → Time) : Cell.Horizon := fun z => b z.1

variable {x y : RecordZ}

lemma GoodHalf.axis (hx : GoodHalf x) (hy : GoodHalf y) : RegularAxis (x,y) := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  obtain ⟨m,c,hm,rfl⟩ := hy
  exact ⟨n,m,b,c,hn,hm,rfl⟩

lemma SafePair.symm (h : SafePair x y) : SafePair y x :=
  ⟨h.2.1,h.1,fun t z w hz hw => h.2.2 t w z hw hz⟩

lemma patch_jump {n : Counts} (hn : regular n) (b : Cell.Bits) (t : Time) (z : Tag) :
    HalfJump (Cell.storeField (Cell.fieldOf n b)) t z ↔
      ring n z.1 t ∧ b (z.1,leftLim (n z.1) t) = z.2 := by
  simp only [HalfJump,Cell.storeField,Cell.fieldOf,Int.toNat_natCast,Cell.stream_ring hn]

lemma GoodHalf.unique (hx : GoodHalf x) {t : Time} {z w : Tag}
    (hz : HalfJump x t z) (hw : HalfJump x t w) : z = w := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  obtain ⟨i,e⟩ := z
  obtain ⟨j,f⟩ := w
  obtain ⟨hi,he⟩ := (patch_jump hn b t (i,e)).mp hz
  obtain ⟨hj,hf⟩ := (patch_jump hn b t (j,f)).mp hw
  have hij : i = j := by
    by_contra hn'
    exact hj.2.ne (((hn i).2.2.2.2 t hi).2 j (Ne.symm hn')).symm
  subst j
  exact Prod.ext rfl (he.symm.trans hf)

lemma GoodHalf.toNat (hx : GoodHalf x) :
    Cell.storeField (fun p s => (x p s).toNat) = x := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  funext p t
  simp [Cell.storeField]

end TetrominoDeposition.Shells.Selected
