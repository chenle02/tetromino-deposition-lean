/-
Le Chen. Finiteness of the two faces and the layers at launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Flow
public import TetrominoDeposition.Shells.Selected.PatchDef

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Graphical (Time regular)
open Cell (AxisZ Tag)
open Selected (patch_jump GoodHalf HalfJump)

variable {X : AxisZ} {a b t : ℝ} {J : Set ℤ}

lemma flow_unique (h : RegularAxis X) {z w : Tag}
    (hz : Launch X t z) (hw : Launch X t w) : z = w := by
  obtain ⟨n,m,g,f,hn,hm,rfl⟩ := h
  change HalfJump (if 0 < t then _ else _) _ z at hz
  change HalfJump (if 0 < t then _ else _) _ w at hw
  by_cases hp : 0 < t <;> simp only [hp, ↓reduceIte] at hz hw
  · exact GoodHalf.unique ⟨n,g,hn,rfl⟩ hz hw
  · exact GoodHalf.unique ⟨m,f,hm,rfl⟩ hz hw

lemma flow_times (h : RegularAxis X) (a b : ℝ) (i : ℤ) :
    {t | t ∈ Icc a b ∧ ∃ e, Launch X t (i,e)}.Finite := by
  obtain ⟨n,m,g,f,hn,hm,rfl⟩ := h
  apply ((((hn i).2.2.2.1 b.toNNReal).image (fun t : Time => (t : ℝ))).union
    (((hm i).2.2.2.1 (-a).toNNReal).image (fun t : Time => -(t : ℝ)))).subset
  rintro t ⟨⟨hat,htb⟩,e,ht⟩
  by_cases hp : 0 < t
  · left
    refine ⟨|t|.toNNReal,⟨?_,?_⟩,?_⟩
    · exact Real.toNNReal_mono (by rwa [abs_of_pos hp])
    · apply ((patch_jump hn g _ (i,e)).mp _).1
      simpa only [Launch,ite_eq_left hp,HalfJump] using ht
    · simp [abs_of_pos hp,hp.le]
  · right
    have hle := le_of_not_gt hp
    refine ⟨|t|.toNNReal,⟨?_,?_⟩,?_⟩
    · exact Real.toNNReal_mono (by rw [abs_of_nonpos hle]; exact neg_le_neg hat)
    · apply ((patch_jump hm f _ (i,e)).mp _).1
      simpa only [Launch,ite_eq_right hp,HalfJump] using ht
    · simp [abs_of_nonpos hle,neg_nonneg.mpr hle]

def vertices (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Set (Layer × ℤ) :=
  {v | Vertex a b J X v.1 v.2}

lemma vertices_finite (h : RegularAxis X) (hJ : J.Finite) (a b : ℝ) :
    (vertices a b J X).Finite := by
  have hf := hJ.biUnion fun i _ => flow_times h a b i
  apply ((((hf.image before).union (hf.image after)).insert (before a) |>.insert
    (after b)).prod hJ).subset
  rintro ⟨c,i⟩ ⟨hi,hc⟩
  refine ⟨?_,hi⟩
  rcases hc with h₁|h₂|⟨t,ht,j,hj,e,he,hc⟩
  · exact Or.inr (Or.inl h₁)
  · exact Or.inl h₂
  · right
    right
    have hx : t ∈ ⋃ i ∈ J, {s | s ∈ Icc a b ∧ ∃ f, Launch X s (i,f)} :=
      mem_biUnion hj ⟨ht,e,he⟩
    exact hc.elim (fun h => Or.inl ⟨t,hx,h.symm⟩) (fun h => Or.inr ⟨t,hx,h.symm⟩)

end TetrominoDeposition.Shells.Interior
