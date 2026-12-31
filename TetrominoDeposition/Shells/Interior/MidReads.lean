/-
Le Chen. The joint near event and its two localized sections. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MidSite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

def PairLocal (a b : ℝ) (E : Set Cell.Copies) : Prop :=
  ∀ Y, RegularAxis Y → LocalSet a b {X | (X,Y) ∈ E} ∧ LocalSet a b {X | (Y,X) ∈ E}

lemma mid_eq {X Y : AxisZ} {a t : ℝ} (y w d : ℝ)
    (h : ∀ u ∈ Icc a (a+t), ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X u z ↔ Launch Y u z)) :
    Mid a t y w d X = Mid a t y w d Y := by
  ext z
  rw [mid_iff,mid_iff,same_slab h]

lemma near_reads (a t y w d h : ℝ) :
    ∃ E, ReadsPair (fun X => let Y := Mid a t y w d
          Near h (Y X.1) (Y X.2)) E ∧ PairLocal a (a+t) E := by
  choose A hA _hl using mid_reads a t y w d
  let E : Set Cell.Copies := {X | ∃ i, X.1 ∈ A i ∧ ∃ j, X.2 ∈ A j ∧ |(i:ℝ)-j| ≤ h}
  have hm : MeasurableSet E :=
    Graphical.test_exists fun i => ((hA i).1.preimage measurable_fst).inter
      (Graphical.test_exists fun j => ((hA j).1.preimage measurable_snd).inter
        (Graphical.test_const _))
  have he (X Y : AxisZ) (hx : RegularAxis X) (hy : RegularAxis Y) :
      (X,Y) ∈ E ↔ Near h (Mid a t y w d X) (Mid a t y w d Y) := by
    simp only [E,Near,mem_ofPred_eq,fun i => (hA i).2 X hx,fun j => (hA j).2 Y hy]
  refine ⟨E,⟨hm,fun X hx hy => he X.1 X.2 hx hy⟩,fun Y hy => ⟨⟨hm.preimage
    measurable_prodMk_right,?_⟩,⟨hm.preimage measurable_prodMk_left,?_⟩⟩⟩
  · intro U V hu hv hs
    change ((U,Y) ∈ E) = ((V,Y) ∈ E)
    exact propext (by rw [he _ _ hu hy,he _ _ hv hy,mid_eq y w d hs])
  · intro U V hu hv hs
    change ((Y,U) ∈ E) = ((Y,V) ∈ E)
    exact propext (by rw [he _ _ hy hu,he _ _ hy hv,mid_eq y w d hs])

end TetrominoDeposition.Shells.Interior
