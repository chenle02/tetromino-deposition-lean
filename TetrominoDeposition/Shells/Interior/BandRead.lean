/-
Le Chen. Read the covering property of one deterministic weighted list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandChoice
public import TetrominoDeposition.Shells.Interior.BandLabels
public import TetrominoDeposition.Shells.Interior.CertBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Graphical (test_forall test_imp)
open Diameter (read_site layer_const)

variable {a b v d : ℝ} {J : Set ℤ} {X Y : AxisZ} {p : History} {k : ℕ}

lemma label_exists (h : Light a b v d J X k) (hab : a < b) (hs : FiniteSearch X)
    (hx : Cutting X) (hj : J.Finite) :
    ∃ l : Label, l.Fits a b J k ∧ l.Covers a b v d J X := by
  obtain ⟨n,c,i,w,hc,hw,hp⟩ := h
  choose r hr he using fun j => stamp_choice (hc j).1 hab hs hx hj v d
  obtain ⟨q,hq,hk⟩ := round_weights w hw
  let l : Label := ⟨n,fun j => (r j,i j,q j)⟩
  refine ⟨l,⟨fun j => ⟨hr j,(hc j).1.1,(hc j).2.trans (hq j)⟩,hk⟩,fun p h => ?_⟩
  refine (hp p h).trans (Finset.sum_le_sum fun j _ => ?_)
  change _ ≤ if p.site (stamp a b (r j)) = i j then (q j:ℝ) else 0
  rw [he j p h]
  split
  · exact hq j
  · exact le_rfl

lemma box_persist (h : BoxCrossing v a b d J X p)
    (hs : ∀ t ∈ Icc a b, ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X t z ↔ Launch Y t z)) :
    BoxCrossing v a b d J Y p :=
  ⟨⟨Diameter.splice_persist h.1.1 (fun _ hl hr _ => hs _ ⟨time_mono hl,time_mono hr⟩ _ trivial),
    h.1.2⟩,h.2⟩

lemma label_reads (l : Label) (a b v d : ℝ) (J : Set ℤ) :
    ∃ A, Reads (l.Covers a b v d J) A ∧ LocalSet a b A := by
  let A := {X | ∀ j, X ∈ boxSet v a b d J j → l.Collects a b (scriptBand a b j X)}
  have hm : MeasurableSet A := by
    refine test_forall fun j => test_imp (boxSet_meas _ _ _ _ _ _) ?_
    let f (x : Fin l.1 → ℤ) := ∑ j, if x j = l.pos j then l.wt j else 0
    let g (X : AxisZ) (m : Fin l.1) := (scriptBand a b j X).site (l.cut a b m)
    have hg : Measurable g := Measurable.of_eval fun m =>
      read_site (before a) (after b) j (layer_const (l.cut a b m))
    exact measurableSet_le measurable_const ((measurable_of_countable f).comp hg)
  have he (X) (hX : RegularAxis X) : X ∈ A ↔ l.Covers a b v d J X := by
    refine ⟨fun h p hp => ?_,fun h j hj => h _ (boxSet_sound hX hj)⟩
    obtain ⟨j,hj,rfl⟩ := (boxCrossing_iff hX).mp hp
    exact h j hj
  refine ⟨A,⟨hm,he⟩,hm,fun X Y hX hY hs => propext ?_⟩
  change X ∈ A ↔ Y ∈ A
  rw [he X hX,he Y hY]
  exact ⟨fun h p hp => h p (box_persist hp fun _ ht _ hz => (hs _ ht _ hz).symm),
    fun h p hp => h p (box_persist hp hs)⟩

end TetrominoDeposition.Shells.Interior
