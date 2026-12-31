/- Le Chen. V.3. Read a midpoint by checking every script with the same endpoints. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Diameter (Script readSet readSet_meas readHistory readHistory_iff readHistory_valid
  read_start read_finish read_site layer_const)

def Points (a t y w d : ℝ) (X : AxisZ) : Set ℤ :=
  {z | ∃ p, slab a t X p ∧
    (∀ q, slab a t X q → q.start = p.start → q.finish = p.finish →
      Anchor.pay q ≤ Anchor.pay p + d) ∧
    p.start ∈ siteWindow y w ∧ p.finish ∈ siteWindow y w ∧ p.site (middle a t) = z}

lemma points_reads (a t y w d : ℝ) (z : ℤ) :
    ∃ E, Reads (fun X => z ∈ Points a t y w d X) E := by
  let l := before a
  let r := after (a+t)
  let f := readHistory l r
  have hm (i : Script) : Measurable (fun X => Anchor.pay (f i X)) := by
    simp only [f,Anchor.pay,readHistory,List.length_map]
    exact measurable_const
  let admissible (X : AxisZ) (i : Script) :=
    X ∈ readSet l r i ∧
    (∀ j, X ∈ readSet l r j → (f j X).start = (f i X).start →
      (f j X).finish = (f i X).finish → Anchor.pay (f j X) ≤ Anchor.pay (f i X) + d) ∧
    (f i X).start ∈ siteWindow y w ∧ (f i X).finish ∈ siteWindow y w ∧
    (f i X).site (middle a t) = z
  refine ⟨{X | ∃ i, admissible X i},Graphical.test_exists fun i => ?_,fun X hX => ⟨?_,?_⟩⟩
  · have hw := Set.to_countable (siteWindow y w) |>.measurableSet
    exact (readSet_meas l r i).inter ((Graphical.test_forall fun j =>
      Graphical.test_imp (readSet_meas l r j) (Graphical.test_imp
        (measurableSet_eq_fun (read_start l r j) (read_start l r i))
        (Graphical.test_imp (measurableSet_eq_fun (read_finish l r j) (read_finish l r i))
          (measurableSet_le (hm j) ((hm i).add (measurable_const (a := d))))))).inter
      ((hw.preimage (read_start l r i)).inter ((hw.preimage (read_finish l r i)).inter
      (measurableSet_eq_fun (read_site l r i (layer_const (middle a t))) (measurable_const (a := z))))))
  · rintro ⟨i,hi,hu,h⟩
    refine ⟨f i X,readHistory_valid hX hi,?_,h⟩
    intro q hq
    obtain ⟨j,hj,rfl⟩ := (readHistory_iff hX).mp hq
    exact hu j hj
  · rintro ⟨p,hp,hu,h⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,fun _ hj => hu _ (readHistory_valid hX hj),h⟩

lemma points_eq {X Y : AxisZ} {a t : ℝ} (y w d : ℝ)
    (h : ∀ u ∈ Icc a (a+t), ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X u z ↔ Launch Y u z)) :
    Points a t y w d X = Points a t y w d Y := by
  ext z
  simp only [Points,mem_ofPred_eq,same_slab h]

lemma local_reads (a t y w d h : ℝ) :
    ∃ E, ReadsPair (fun X => let Y := Points a t y w d
          Near h (Y X.1) (Y X.2)) E ∧ PairLocal a (a+t) E := by
  choose A hA using points_reads a t y w d
  let E : Set Cell.Copies := {X | ∃ i, X.1 ∈ A i ∧ ∃ j, X.2 ∈ A j ∧ |(i:ℝ)-j| ≤ h}
  have hm : MeasurableSet E :=
    Graphical.test_exists fun i => ((hA i).1.preimage measurable_fst).inter
      (Graphical.test_exists fun j => ((hA j).1.preimage measurable_snd).inter
        (Graphical.test_const _))
  have he (X Y : AxisZ) (hx : RegularAxis X) (hy : RegularAxis Y) :
      (X,Y) ∈ E ↔ Near h (Points a t y w d X) (Points a t y w d Y) := by
    simp only [E,Near,mem_ofPred_eq,fun i => (hA i).2 X hx,fun j => (hA j).2 Y hy]
  refine ⟨E,⟨hm,fun X hx hy => he X.1 X.2 hx hy⟩,fun Y hy => ⟨⟨hm.preimage
    measurable_prodMk_right,?_⟩,⟨hm.preimage measurable_prodMk_left,?_⟩⟩⟩
  · intro U V hu hv hs
    change ((U,Y) ∈ E) = ((V,Y) ∈ E)
    exact propext (by rw [he _ _ hu hy,he _ _ hv hy,points_eq y w d hs])
  · intro U V hu hv hs
    change ((Y,U) ∈ E) = ((Y,V) ∈ E)
    exact propext (by rw [he _ _ hy hu,he _ _ hy hv,points_eq y w d hs])

end TetrominoDeposition.Sh.SquareClose
