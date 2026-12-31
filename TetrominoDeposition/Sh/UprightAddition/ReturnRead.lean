/-
Le Chen. T:sh-order, I11c. A local measurable test for one confined return. Book, Chapter 20.
Adapts Shells.Interior.CylRead and Shells.Diameter.SeeScore.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Readers
public import TetrominoDeposition.Sh.UprightAddition.Supply

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Diameter (readHistory readHistory_iff readHistory_valid readSet readSet_meas Script
  read_finish read_start probe_read read_site)
open Graphical (test_exists test_forall test_imp)

variable {A : Payment} {S : Scales} {v a s R : ℝ} {i : ℤ}

private lemma script_score (A : Payment) (v : ℝ) (l r : Layer) (j : Script) :
    Measurable (fun X => score A v (readHistory l r j X)) := by
  have he : (fun X => score A v (readHistory l r j X)) =
      fun _ => score A v (readHistory l r j 0) := by
    funext X
    unfold score
    rw [show A.total (readHistory l r j X) = A.total (readHistory l r j 0)
        from script_total A j.2 X 0]
    rfl
  rw [he]
  exact measurable_const

private lemma script_probes (l r : Layer) (j : Script) (I : Set ℤ) :
    MeasurableSet {X | Interior.Probed l r I X (readHistory l r j X)} := by
  unfold Interior.Probed
  refine test_forall fun e => test_imp ((probe_read l r e).inside l r) ?_
  exact (Set.to_countable I).measurableSet.preimage (read_site l r j (probe_read l r e))

private lemma return_persist {X Y : AxisZ} (h : Return A S v a s i R X)
    (he : ∀ t ∈ Icc a (a+s), ∀ z : Cell.Tag, z.1 ∈ (Set.univ : Set ℤ) →
      (Launch X t z ↔ Launch Y t z)) :
    Return A S v a s i R Y := by
  obtain ⟨p,hp,hi,hj,hc,hg⟩ := h
  exact ⟨p,Interior.cyl_persist hp hc (fun t ht z _ => he t ht z trivial),hi,hj,hc,hg⟩

lemma return_read (A : Payment) (S : Scales) (v a s : ℝ) (i : ℤ) (R : ℝ) :
    ∃ E, Reads (Return A S v a s i R) E ∧
      (Diameter.Region.mk a (a+s) univ).Local (fun X => X ∈ E) := by
  let l := before a
  let r := before (a+s)
  let J := siteWindow i (R*S.W s)
  let E := {X | ∃ j : Script, X ∈ readSet l r j ∧
    (readHistory l r j X).start = i ∧ (readHistory l r j X).finish = i ∧
    Interior.Probed l r J X (readHistory l r j X) ∧
    S.B s ≤ score A v (readHistory l r j X)}
  have hm : MeasurableSet E :=
    test_exists fun j => (readSet_meas l r j).inter
      ((measurableSet_eq_fun (read_start l r j) measurable_const).inter
      ((measurableSet_eq_fun (read_finish l r j) measurable_const).inter
      ((script_probes l r j J).inter (measurableSet_le measurable_const (script_score A v l r j)))))
  have he (X) (hx : RegularAxis X) : X ∈ E ↔ Return A S v a s i R X := by
    constructor
    · rintro ⟨j,hj,hi,hf,hp,hs⟩
      have h := readHistory_valid hx hj
      exact ⟨_,h,hi,hf,(Interior.cyl_confines_iff hx h).mpr hp,hs⟩
    · rintro ⟨p,hp,hi,hf,hc,hs⟩
      obtain ⟨j,hj,rfl⟩ := (readHistory_iff hx).mp hp
      exact ⟨j,hj,hi,hf,(Interior.cyl_confines_iff hx hp).mp hc,hs⟩
  refine ⟨E,⟨hm,he⟩,?_⟩
  intro X Y hx hy hxy
  apply propext
  change X ∈ E ↔ Y ∈ E
  rw [he _ hx,he _ hy]
  exact ⟨fun h => return_persist h hxy,
    fun h => return_persist h (fun t ht z hz => (hxy t ht z hz).symm)⟩

end TetrominoDeposition.Sh.A3
