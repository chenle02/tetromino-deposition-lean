/-
T:sh-order, unit 7. Measurable arrival and continuation scores, including the shift of the
labels after each trial launch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.PriceIntProofCut

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar.PriceIntProof

open Graphical Cell Exchange.PriceTable

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Work on the subspace of good clocks. Here a model agrees everywhere. -/
abbrev Model (F : X → WithBot ℝ) := WbMeas univ F

def constant (a : WithBot ℝ) : Model (fun _ : X => a) := by
  cases a with
  | bot => exact WbMeas.botW
  | coe r => exact WbMeas.constW r

lemma val_meas {F : X → WithBot ℝ} (f : Model F) :
    Measurable (fun x => WithBot.unbotD 0 (F x)) :=
  (funext fun x => f.val_eq x (mem_univ x)).symm ▸ f.val_meas

lemma strict {F G : X → WithBot ℝ} (f : Model F) (g : Model G) :
    MeasurableSet {x | F x < G x} := by
  simpa only [mem_univ, true_and] using WbMeas.ltMeas MeasurableSet.univ f g

def branch {C : X → Prop} [∀ x, Decidable (C x)] {F G : X → WithBot ℝ}
    (hc : MeasurableSet {x | C x}) (f : Model F) (g : Model G) :
    Model (fun x => if C x then F x else G x) :=
  (WbMeas.iteW (hc.inter MeasurableSet.univ) MeasurableSet.univ f g).congr
    fun x _ => by by_cases h : C x <;> simp [h]

/-- Data shared by a single price section and the full parameter space.
The singleton column already includes its offer B. -/
structure Table (N : X → Counts) (R : X → Time) (hor : Time) (l : Ordered.Offers)
    (B : X → ℝ) where
  valid : ∀ x, good (N x)
  price : Measurable B
  list (y : ℤ) : Model fun x => dA (N x) edgeMarks (R x) hor l y
  single (y : ℤ) : Model fun x => dJ (N x) edgeMarks (R x) hor l y + (B x : WithBot ℝ)
  cont (y : ℤ) : Model fun x => hMax (N x) edgeMarks (R x) y
  totalA : Measurable fun x => mAVal (N x) edgeMarks hor l
  totalJ : Measurable fun x => mJVal (N x) edgeMarks hor l

namespace Table

def sectionAt {n : Counts} (hn : good n) (r hor : Time) (l : Ordered.Offers) :
    Table (fun _ : ℝ => n) (fun _ => r) hor l id where
  valid := fun _ => hn
  price := measurable_id
  list _ := constant _
  single _ := WbMeas.addW (constant _) (WbMeas.constFun measurable_id)
  cont _ := constant _
  totalA := measurable_const
  totalJ := measurable_const

def moving (fixed : ScoresMeas.{u}) {N : X → Counts} {R B : X → ℝ}
    (hn : ∀ x, good (N x)) (hN : Measurable N) (hR : Measurable R) (hB : Measurable B)
    (hor : Time) (l : Ordered.Offers) :
    Table N (fun x => (R x).toNNReal) hor l B := by
  have cut := cutScoresMeas fixed X N (fun _ => edgeMarks) R univ
    hN measurable_const hR MeasurableSet.univ (fun x _ => hn x)
  have total := (fixed X N (fun _ => edgeMarks) univ hN measurable_const
    MeasurableSet.univ (fun x _ => hn x)).2 hor l
  refine ⟨hn, hB, ?_, ?_, ?_, val_meas total.1.some, val_meas total.2.some⟩
  · intro y
    exact (WbMeas.finSupW Finset.univ (fun k : Fin l.size =>
      WbMeas.addW (WbMeas.constW (l.offer k)) ((cut y (l.site k)).1 hor).some)).some
  · intro y
    exact WbMeas.addW ((cut y l.j).1 hor).some (WbMeas.constFun hB)
  · intro y
    exact WbMeas.sSupZ MeasurableSet.univ (fun z => (cut z y).2.some)
      (fun x _ => Exchange.PriceIdentity.range_finite_of_support_finite (finite_pval (hn x) _ _ _))

variable {N : X → Counts} {R : X → Time} {hor : Time} {l : Ordered.Offers}
  {B : X → ℝ} (t : Table N R hor l B)

def arrival (y : ℤ) : Model (fun x => fArr (N x) edgeMarks (R x) hor l (B x) y) :=
  WbMeas.maxW (t.list y) (t.single y)

include t in
lemma leftLabel (y : ℤ) :
    MeasurableSet {x | labAt (N x) edgeMarks (R x) hor l (B x) y = some true} := by
  have hbot := WbMeas.eqMeas MeasurableSet.univ (t.arrival y) WbMeas.botW
  have he := hbot.compl.inter (strict (t.list y) (t.single y)).compl
  convert he using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_univ, true_and, labAt]
  split_ifs <;> simp_all only [not_true_eq_false, not_false_eq_true, false_and, true_and,
    reduceCtorEq, Option.some.injEq]

def launched (z y : ℤ) :
    Model (fun x => launchArr stay move z (fArr (N x) edgeMarks (R x) hor l (B x)) y) := by
  unfold launchArr
  by_cases hy : y = z
  · simp only [hy, ite_true]
    exact WbMeas.addW (t.arrival z) (WbMeas.constW stay)
  · simp only [ite_eq_right hy]
    by_cases h : y = z - 1 ∨ y = z + 1
    · simp only [ite_eq_left h]
      exact WbMeas.maxW (t.arrival y) (WbMeas.addW (t.arrival z) (WbMeas.constW move))
    · simp only [ite_eq_right h]
      exact t.arrival y

include t in
lemma launchedLabel (z y : ℤ) :
    MeasurableSet {x | launchLab move z (fArr (N x) edgeMarks (R x) hor l (B x))
      (labAt (N x) edgeMarks (R x) hor l (B x)) y = some true} := by
  unfold launchLab
  by_cases h : y = z - 1 ∨ y = z + 1
  · simp only [ite_eq_left h]
    have hc := strict (t.arrival y) (WbMeas.addW (t.arrival z) (WbMeas.constW move))
    convert (hc.inter (t.leftLabel z)).union (hc.compl.inter (t.leftLabel y)) using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    split_ifs with hxy <;> simp [hxy]
  · simp only [ite_eq_right h]
    exact t.leftLabel y

def shifted (z y : ℤ) :
    Model (fun x => Exchange.PriceSample.shiftArr
      (launchArr stay move z (fArr (N x) edgeMarks (R x) hor l (B x)))
      (launchLab move z (fArr (N x) edgeMarks (R x) hor l (B x))
        (labAt (N x) edgeMarks (R x) hor l (B x))) y) :=
  WbMeas.maxW (branch (t.launchedLabel z y) WbMeas.botW (t.launched z y))
    (branch (t.launchedLabel z (y+1)) (t.launched z (y+1)) WbMeas.botW)

def best (z : ℤ) : Model (fun x => sSup (range fun y : ℤ =>
    Exchange.PriceSample.shiftArr
      (launchArr stay move z (fArr (N x) edgeMarks (R x) hor l (B x)))
      (launchLab move z (fArr (N x) edgeMarks (R x) hor l (B x))
        (labAt (N x) edgeMarks (R x) hor l (B x))) y + hMax (N x) edgeMarks (R x) y)) := by
  apply WbMeas.sSupZ MeasurableSet.univ (fun y => WbMeas.addW (t.shifted z y) (t.cont y))
  intro x _
  apply finite_totals
  apply finite_shift
  exact ((finite_fArr (t.valid x)).union (by simp)).subset support_launchArr

end Table

end TetrominoDeposition.Bar.PriceIntProof
