/-
Le Chen. Cut a strip only at posts taken by the finite family. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackJoin

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)

variable {ι : Type} {X : AxisZ} {J : Set ℤ} {p : ι → History} {a b c : Layer}

def Active (p : ι → History) (c : Layer) : Prop :=
  ∃ i, ∃ d ∈ (p i).steps, d.post = c

lemma Strip.layer (hs : Strip X J p a b) (ha : Active p c) : IsLayer none c := by
  obtain ⟨i,d,hd,rfl⟩ := ha
  obtain ⟨_,_,_,_,hr⟩ := (hs.valid i).2.2.2.2.1 d hd
  obtain ⟨_,_,_,_,he,_⟩ := Diameter.splice_required.mp hr
  rw [he]
  exact .inr (.inl rfl)

lemma piece_post {d : Decision} {i : ι} (hd : d ∈ (piece p a b i).steps) :
    d.post ∈ Ioc a b ∧ Active p d.post := by
  simp only [piece,History.restrict,List.mem_filter,decide_eq_true_eq] at hd
  exact ⟨hd.2,i,d,hd.1,rfl⟩

lemma posts_or_single (p : ι → History) (a b : Layer) :
    (∃ u ∈ Ioc a b, ∃ v ∈ Ioc a b, Active p u ∧ Active p v ∧ u < v) ∨
      OnePost (piece p a b) := by
  by_cases h : ∃ u ∈ Ioc a b, ∃ v ∈ Ioc a b, Active p u ∧ Active p v ∧ u < v
  · exact .inl h
  right
  intro i d hd j e he
  obtain ⟨hx,h₁⟩ := piece_post hd
  obtain ⟨hy,h₂⟩ := piece_post he
  exact le_antisymm (le_of_not_gt fun hl => h ⟨_,hy,_,hx,h₂,h₁,hl⟩)
    (le_of_not_gt fun hl => h ⟨_,hx,_,hy,h₁,h₂,hl⟩)

lemma Strip.split (hs : Strip X J p a b) (hc : c ∈ Ioc a b) (hl : IsLayer none c) :
    Strip X J p a c ∧ Strip X J p c b := by
  exact ⟨⟨hs.valid,hs.confined,hs.first,hl,fun i =>
      ⟨(hs.span i).1,hc.1.le,hc.2.trans (hs.span i).2.2⟩⟩,
    ⟨hs.valid,hs.confined,hl,hs.last,fun i =>
      ⟨(hs.span i).1.trans hc.1.le,hc.2,(hs.span i).2.2⟩⟩⟩

end Pack

end TetrominoDeposition.Shells.Interior
