/-
Le Chen. An exact countable reader for disjoint box crossings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertRelation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (Script)
open Graphical (test_exists test_forall test_imp test_const)

lemma many_crossing_reads (v a b d : ℝ) (J : Set ℤ) (k : ℕ) :
    ∃ A, Reads (ManyCrossings v a b d J k) A := by
  let S (X : AxisZ) (i : Fin k → Script) :=
    (∀ j, X ∈ boxSet v a b d J (i j)) ∧
    ∀ j l, j ≠ l → SiteTest (· ≠ ·) a (scriptBand a b (i j) X) (scriptBand a b (i l) X)
  have hm (i : Fin k → Script) : MeasurableSet {X | S X i} :=
    (test_forall fun j => boxSet_meas v a b d J (i j)).inter
      (test_forall fun j => test_forall fun l => test_imp (test_const (j ≠ l))
        (siteTest_meas measurable_id measurable_id (· ≠ ·) a b (i j) (i l)))
  refine ⟨{X | ∃ i, S X i},test_exists hm,fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,hb,hs⟩
    have hp (j : Fin k) := boxSet_sound hX (hb j)
    exact ⟨_,hp,fun j l hjl =>
      (siteTest_apart (hp j).1.1 (hp l).1.1).mp (hs j l hjl)⟩
  · rintro ⟨p,hp,ha⟩
    choose i hi he using fun j => (boxCrossing_iff hX).mp (hp j)
    refine ⟨i,hi,fun j l hjl => ?_⟩
    rw [he,he]
    exact (siteTest_apart (hp j).1.1 (hp l).1.1).mpr (ha hjl)

end TetrominoDeposition.Shells.Interior
