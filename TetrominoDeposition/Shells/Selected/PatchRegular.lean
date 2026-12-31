/-
Le Chen. Regularity from unit jumps and distinct launch times. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)

variable {n m : Counts} {i j : ℤ} {t : Time}

lemma patch_left_const (hn : regular n) (i : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[<] t, n i r = leftLim (n i) t := by
  have h := (hn i).2.1.tendsto_leftLim t
  rwa [nhds_discrete,tendsto_pure] at h

lemma patch_right_const (hn : regular n) (i : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[>] t, n i r = n i t := by
  have h : Tendsto (n i) (𝓝[>] t) (𝓝 (n i t)) := (hn i).2.2.1.isRightContinuous t
  rwa [nhds_discrete,tendsto_pure] at h

lemma patch_distinct (hn : regular n) (hi : ring n i t) (hj : ring n j t) : i = j := by
  by_contra h
  exact hj.2.ne (((hn i).2.2.2.2 t hi).2 j (Ne.symm h)).symm

lemma patch_regular (h₀ : ∀ i, n i 0 = 0) (hm : ∀ i, Monotone (n i))
    (hr : ∀ i t, ∀ᶠ r in 𝓝[>] t, n i r = n i t)
    (hj : ∀ i t, ring n i t → n i t = leftLim (n i) t + 1)
    (hd : ∀ i j t, ring n i t → ring n j t → i = j) : regular n := by
  intro i
  refine ⟨h₀ i, hm i, ⟨?_, fun t => ⟨_,(hm i).tendsto_leftLim t⟩⟩,?_,?_⟩
  · intro t
    change Tendsto (n i) (𝓝[>] t) (𝓝 (n i t))
    rw [nhds_discrete,tendsto_pure]
    exact hr i t
  · intro T
    exact (CountingPath.finite_jumps (hm i) T).subset fun _ hu => ⟨hu.2.1,hu.1,hu.2.2⟩
  · intro t hi
    refine ⟨hj i t hi,fun j hji => le_antisymm ?_ ((hm j).leftLim_le le_rfl)⟩
    exact le_of_not_gt fun hh => hji (hd j i t ⟨hi.1,hh⟩ hi)

/-- The two uncoloured sources have no common jump times. -/
def PatchApart (n m : Counts) : Prop :=
  ∀ i j t, ring n i t → ¬ ring m j t

lemma patch_apart {b c : Cell.Bits} (hn : regular n) (hm : regular m)
    (h : SafePair (Cell.storeField (Cell.fieldOf n b)) (Cell.storeField (Cell.fieldOf m c))) :
    PatchApart n m := by
  intro i j t hi hj
  let z := (i,b (i,leftLim (n i) t))
  let w := (j,c (j,leftLim (m j) t))
  exact h.2.2 t z w ((patch_jump hn b t z).mpr ⟨hi,rfl⟩)
    ((patch_jump hm c t w).mpr ⟨hj,rfl⟩)

end TetrominoDeposition.Shells.Selected
