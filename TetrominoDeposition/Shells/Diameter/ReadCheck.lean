/-
Le Chen. Both directions of the launch test for an ordinary history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadLaunch
public import TetrominoDeposition.Shells.Diameter.ReadSite

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

def Due (p : History) (j : Occurrence) (X : AxisZ) : Prop :=
  j.active X ∧ p.first ≤ before (j.stamp X) ∧ after (j.stamp X) ≤ p.last ∧
    p.site (before (j.stamp X)) = j.tag.1

def Records (d : Decision) (j : Occurrence) (X : AxisZ) : Prop :=
  d.post = after (j.stamp X) ∧ d.tag = some j.tag

def Checked (p : History) (X : AxisZ) : Prop :=
  IsLayer none p.first ∧ IsLayer none p.last ∧ p.first ≤ p.last ∧
  p.steps.Pairwise (fun d e => d.post < e.post) ∧
  (∀ d ∈ p.steps, d.Allowed ∧ ∃ j, Due p j X ∧ Records d j X) ∧
  ∀ j, Due p j X → ∃ d ∈ p.steps, Records d j X

def readSet (a b : Layer) (i : Script) : Set AxisZ :=
  {X | Checked (readHistory a b i X) X}

variable {p : History} {X : AxisZ}

lemma Due.required (hX : RegularAxis X) {j : Occurrence} (h : Due p j X) :
    Required X none (p.site (before (j.stamp X))) (before (j.stamp X))
      (after (j.stamp X)) (some j.tag) := by
  rw [h.2.2.2]
  exact .inl ⟨_,j.tag.2,j.launch hX h.1,rfl,rfl,rfl⟩

lemma due_of_required (hX : RegularAxis X) {a b : Layer} {z : Option Cell.Tag}
    (ha : p.first ≤ a) (hb : b ≤ p.last) (hr : Required X none (p.site a) a b z) :
    ∃ j, Due p j X ∧ b = after (j.stamp X) ∧ z = some j.tag := by
  rcases hr with ⟨t,e,ht,rfl,rfl,rfl⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · obtain ⟨j,hj,hs,he⟩ := occurrence_of_launch hX ht
    refine ⟨j,?_⟩
    rw [Due,hs,he]
    exact ⟨⟨hj,ha,hb,rfl⟩,rfl,rfl⟩
  · cases h
  · cases h

lemma checked_iff (hX : RegularAxis X) : Checked p X ↔ p.Valid X none := by
  constructor
  · rintro ⟨ha,hb,hl,ho,hs,hm⟩
    refine ⟨ha,hb,hl,ho,?_,?_⟩
    · intro d hd
      obtain ⟨had,j,hj,hpost,htag⟩ := hs d hd
      rw [hpost,htag]
      exact ⟨had,hj.2.2.1,_,hj.2.1,hj.required hX⟩
    · intro a b z ha' hb' hr
      obtain ⟨j,hj,rfl,rfl⟩ := due_of_required hX ha' hb' hr
      exact hm j hj
  · rintro ⟨ha,hb,hl,ho,hs,hm⟩
    refine ⟨ha,hb,hl,ho,?_,?_⟩
    · intro d hd
      obtain ⟨had,hb',a,ha',hr⟩ := hs d hd
      exact ⟨had,due_of_required hX ha' hb' hr⟩
    · intro j hj
      exact hm _ _ _ hj.2.1 hj.2.2.1 (hj.required hX)

end TetrominoDeposition.Shells.Diameter
