/- Le Chen. T:line-variance (c). From stopped decisions to marked launches. -/
module

public import TetrominoDeposition.EveryJar.RepeatCompare
public import TetrominoDeposition.Cell.BoxReader
public import TetrominoDeposition.Cell.StreamMarkClosure
public import TetrominoDeposition.Cell.DoubleDepth

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function

namespace TetrominoDeposition.EveryJar.Repeat

open Graphical Cell Cell.Retention

variable {O A D : JarHistory} {t u s T : Time} {y a x : ℤ} {g : Mark} {f e : Bool}
  {p : Key} {l : List (Key × ℤ)} {w : Set Time}

variable {Λ : Finset ℤ} {J : List Slot} {X : JarHistory}

structure Accepts (Λ : Finset ℤ) (T : Time) (O D : JarHistory) (E : Bits)
    (A : JarHistory) : Prop where
  ext : Extends O A
  rejected : good D.1
  accept : ∀ a ∈ Λ, ∀ u ∈ Ioc 0 T, ∀ g, fires D.1 D.2 a u g →
    E (slotAt D.1 a u) = true → jarEligible O u a g = true → fires A.1 A.2 a u g

lemma slot_test (hx : good X.1) (hu : u ≤ T)
    (hf : fires (candidates X.1) X.2 a u g) (K : Bits) :
    jarSlot T X K (slotAt (candidates X.1) a u) =
      jarEligible (jarMasked X K true) u a g := by
  have he : stamp (candidates X.1) T (slotAt (candidates X.1) a u) = u :=
    (arrival_of_ring (candidates_good hx).1 hf.1 hu).2
  have hb : X.2 (slotAt (candidates X.1) a u) = g := hf.2
  rw [jarSlot,he,jarTest]
  change jarEligible _ _ a (X.2 (slotAt (candidates X.1) a u)) = _
  rw [hb]

lemma extends_mask (split : JarSplit) (decisions : JarDecisions) (hx : good X.1)
    (hj : chronology Λ 0 T X.1 J) (δ : unitInterval) (x : TrialField) :
    Extends (jarMasked X (keepMask x) true) (jarMasked X (jarChanged δ T X J x) true) := by
  let M := jarChanged δ T X J x
  have hd := (decisions Λ T X hx J hj δ).1 x
  obtain ⟨ho,fo⟩ := split _ hx X.2 (keepMask x) true
  obtain ⟨ha,fa⟩ := split _ hx X.2 M true
  refine ⟨ho,ha,?_,?_⟩
  · intro a u g hf
    obtain ⟨hc,hk⟩ := (fo a u g).mp hf
    exact (fa a u g).mpr ⟨hc,(hd _).1 hk⟩
  intro a u g hf hn
  obtain ⟨hc,hm⟩ := (fa a u g).mp hf
  let z := slotAt (candidates X.1) a u
  rcases (hd z).2.1 hm with hk | ⟨hz,_,ht⟩
  · exact (hn ((fo a u g).mpr ⟨hc,hk⟩)).elim
  have hu : u ≤ T := le_of_not_gt fun hlt =>
    ((hj.1 z).mp hz).2.2.not_ge (((candidates_good hx).1 a).2.1.le_leftLim hlt)
  exact (slot_test hx hu hc M).symm.trans ht

lemma accepts_mask (rule : JarParentRule) (paths : JarParentPaths)
    (split : JarSplit) (decisions : JarDecisions) (hx : good X.1)
    (hj : chronology Λ 0 T X.1 J) (δ : unitInterval) (x : TrialField)
    (hs : jarStopped δ T X J x = false) :
    Accepts Λ T (jarMasked X (keepMask x) true) (jarMasked X (keepMask x) false)
      (compress (keepMask x) false (extraMask x)) (jarMasked X (jarChanged δ T X J x) true) := by
  let K := keepMask x
  let M := jarChanged δ T X J x
  have he := extends_mask split decisions hx hj δ x
  obtain ⟨hd,fd⟩ := split _ hx X.2 K false
  refine ⟨he,hd,?_⟩
  intro a ha u hu g hf hb ht
  have hc := ((fd a u g).mp hf).1
  let z := slotAt (candidates X.1) a u
  have hg := (candidates_good hx).1
  have hz : z ∈ J := (hj.1 z).mpr ⟨ha,(hg a).2.1.le_leftLim hu.1,
    (arrival_of_ring hg hc.1 hu.2).1⟩
  have hx' : extraMask x z = true :=
    (streamMarks.2.1 _ hx K false (extraMask x) a u hf.1).symm.trans hb
  have htest : jarSlot T X M z = true :=
    (slot_test hx hu.2 hc M).trans (preserve rule paths he ht)
  exact ((split _ hx X.2 M true).2 a u g).mpr
    ⟨hc,((decisions Λ T X hx J hj δ).1 x z).2.2 hs hz hx' htest⟩

end TetrominoDeposition.EveryJar.Repeat
