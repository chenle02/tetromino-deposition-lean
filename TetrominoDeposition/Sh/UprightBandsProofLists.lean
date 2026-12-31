/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Rational lists
and an exact local test of their covering property. Adapted from Shells.Interior, BandLabels,
BandRead.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofNodes
public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Diameter (Script Region read_site)
open Graphical (test_forall test_imp test_const)

abbrev Code := (n : ℕ) × (Fin n → Node × ℤ × ℚ)

namespace Code

def node (l : Code) (j : Fin l.1) := (l.2 j).1
def pos (l : Code) (j : Fin l.1) := (l.2 j).2.1
def wt (l : Code) (j : Fin l.1) : ℝ := (l.2 j).2.2

def collects (l : Code) (a b : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  1 ≤ ∑ j, if p.site ((l.node j).layer a b J X) = l.pos j then l.wt j else 0

/-- Locality of this test is a statement on regular records. Its definition
with scripts makes it measurable on the whole coordinate space. -/
def test (l : Code) (a b v d : ℝ) (J : Set ℤ) (k : ℕ) (X : AxisZ) : Prop :=
  (∑ j, l.wt j) < k ∧
  (∀ j, (l.node j).present a b J X ∧ l.pos j ∈ J ∧ 0 ≤ l.wt j) ∧
  ∀ i : Script, X ∈ boxSet v a b d J i → l.collects a b J X (scriptBand a b i X)

variable {X Y : AxisZ} {a b v d : ℝ} {J : Set ℤ} {k : ℕ}

lemma test_meas (l : Code) (a b v d : ℝ) (J : Set ℤ) (k : ℕ) :
    MeasurableSet {X | l.test a b v d J k X} := by
  unfold test
  rw [ofPred_and, ofPred_and]
  refine (test_const _).inter ((test_forall fun j => ?_).inter ?_)
  · rw [ofPred_and]
    exact ((l.node j).present_meas a b J).inter (test_const _)
  refine test_forall fun i => test_imp (boxSet_meas _ _ _ _ _ _) ?_
  let f (x : Fin l.1 → ℤ) := ∑ j, if x j = l.pos j then l.wt j else 0
  let g (X : AxisZ) (j : Fin l.1) := (scriptBand a b i X).site ((l.node j).layer a b J X)
  have hg : Measurable g := Measurable.of_eval fun j =>
    read_site (before a) (after b) i ((l.node j).layerRead a b J)
  exact measurableSet_le measurable_const ((measurable_of_countable f).comp hg)

lemma test_iff (l : Code) (hx : RegularAxis X) :
    l.test a b v d J k X ↔ (∑ j, l.wt j) < k ∧
      (∀ j, (l.node j).present a b J X ∧ l.pos j ∈ J ∧ 0 ≤ l.wt j) ∧
      ∀ p, BoxCrossing v a b d J X p → l.collects a b J X p := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h p hp => ?_,fun h i hi => h _ (boxSet_sound hx hi)⟩
  obtain ⟨i,hi,rfl⟩ := (boxCrossing_iff hx).mp hp
  exact h i hi

lemma test_local (l : Code) (a b v d : ℝ) (J : Set ℤ) (k : ℕ) :
    (Region.mk a b J).Local (l.test a b v d J k) := by
  intro X Y hx hy h
  have he := times_local a b J X Y hx hy h
  have hb (p) : BoxCrossing v a b d J X p ↔ BoxCrossing v a b d J Y p :=
    ⟨fun hp => ⟨⟨cyl_persist hp.1.1 hp.2 h,hp.1.2⟩,hp.2⟩,
     fun hp => ⟨⟨cyl_persist hp.1.1 hp.2 (fun t ht z hz => (h t ht z hz).symm),hp.1.2⟩,hp.2⟩⟩
  exact propext (by
    rw [l.test_iff hx,l.test_iff hy]
    simp only [hb,fun j => (l.node j).present_eq he,collects,fun j => (l.node j).layer_eq he])

lemma of_light (hx : RegularAxis X) (hj : J.Finite) (h : Light a b v d J X k) :
    ∃ l : Code, l.test a b v d J k X := by
  obtain ⟨n,c,i,w,hc,hw,hp⟩ := h
  choose r hr he using fun j => Node.of_vertex hx hj (hc j).1
  obtain ⟨q,hq,hk⟩ := round_weights w hw
  let l : Code := ⟨n,fun j => (r j,i j,q j)⟩
  refine ⟨l,(l.test_iff hx).mpr ⟨hk,fun j => ⟨hr j,(hc j).1.1,(hc j).2.trans (hq j)⟩,?_⟩⟩
  intro p h
  refine (hp p h).trans (Finset.sum_le_sum fun j _ => ?_)
  change _ ≤ if p.site ((r j).layer a b J X) = i j then (q j:ℝ) else 0
  rw [he]
  split
  · exact hq j
  · exact le_rfl

end Code

end TetrominoDeposition.Shells.Interior.BarBand
