/-
Le Chen. S6 insertion. Finite sets of active entries and their exact multiplicities. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadBits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {b : Band} {x d y : Code} {t : ℝ} {z w : Tag}

def atoms (x : Code) : Finset Point := (Finset.range x.1).image x.2

lemma mem_atoms (x : Code) (p : Point) : p ∈ atoms x ↔ Holds x p.1 p.2 := by
  simp [atoms,Holds]

lemma times_finite (x : Code) : {t | ∃ z, Holds x t z}.Finite := by
  refine ((Set.finite_Iio x.1).image (fun i => (x.2 i).1)).subset ?_
  rintro t ⟨z,i,hi,he⟩
  exact ⟨i,hi,congrArg Prod.fst he⟩

lemma proper_index (hx : Proper b x) {i j : ℕ} (hi : i < x.1) (hj : j < x.1)
    (he : (x.2 i).1 = (x.2 j).1) : i = j := by
  rcases lt_trichotomy i j with hl|heq|hl
  · exact ((hx.2.1 i j hl hj).ne he).elim
  · exact heq
  · exact ((hx.2.1 j i hl hi).ne he.symm).elim

lemma proper_tag (hx : Proper b x) (hz : Holds x t z) (hw : Holds x t w) : z = w := by
  obtain ⟨i,hi,h⟩ := hz
  obtain ⟨j,hj,h'⟩ := hw
  have he := proper_index hx hi hj (by rw [h,h'])
  subst j
  exact congrArg Prod.snd (h.symm.trans h')

lemma atoms_card (hx : Proper b x) : (atoms x).card = x.1 := by
  rw [atoms,Finset.card_image_of_injOn,Finset.card_range]
  exact fun _ hi _ hj he => proper_index hx (Finset.mem_range.mp hi)
    (Finset.mem_range.mp hj) (congrArg Prod.fst he)

lemma atoms_disjoint (hf : Fresh b x d) : Disjoint (atoms x) (atoms d) := by
  exact Finset.disjoint_left.mpr fun p hp hd =>
    hf.2.2 _ _ _ ((mem_atoms _ _).mp hp) ((mem_atoms _ _).mp hd)

lemma atoms_union (he : ∀ t z, Holds y t z ↔ Holds x t z ∨ Holds d t z) :
    atoms y = atoms x ∪ atoms d := by
  ext p
  rw [Finset.mem_union,mem_atoms,mem_atoms,mem_atoms,he]

lemma merged_of_points (hx : Proper b x) (hf : Fresh b x d) (hy : Proper b y)
    (he : ∀ t z, Holds y t z ↔ Holds x t z ∨ Holds d t z) : Merged b x d y := by
  refine ⟨hy,?_,he⟩
  rw [← atoms_card hy,atoms_union he,Finset.card_union_of_disjoint (atoms_disjoint hf),
    atoms_card hx,atoms_card hf.1]

end TetrominoDeposition.Shells.Insertion
