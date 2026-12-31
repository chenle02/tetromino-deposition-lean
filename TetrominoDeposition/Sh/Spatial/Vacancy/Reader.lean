/- Le Chen. A measurable version on the product of the past and future fields. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Paths
public import TetrominoDeposition.Sh.VacancyLaws.Arrays
import Mathlib.Probability.IdentDistribIndep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Exchange.PriceIdentity Sh.Vacancy.Observe
open Sh.Vacancy (Rows BoundedRows Sorted generator)
open Cell (initialWindow moveWindow)
universe u


abbrev Data := (ℤ → ℝ) × AnchorField

def decode (r : ℝ) : WithBot ℝ := if 0 ≤ r then ↑r else ⊥

def liftRow (r : Data → ℝ) (G : Set Data) (hr : Measurable r) :
    RWbMeas G (fun z => decode (r z)) :=
  ⟨{z | r z < 0},fun z => max (r z) 0,measurableSet_lt hr measurable_const,
    hr.max measurable_const,fun z _ => by simp [decode],
    fun z _ => by unfold decode; split <;> simp_all; linarith⟩

def extract (d : Time) (n : ℕ) (z : Data) : Rows :=
  ⟨fun i => decode ((z.2 0 (initialWindow d)).1 i),
   fun i => decode ((z.2 n (initialWindow d)).1 (i-n)),
   fun i => ↑(z.1 (i+1))⟩

def reader (d : Time) (n : ℕ) :
    Scan {z | BoundedRows (extract d n z)} (extract d n) where
  a i := liftRow (fun z => (z.2 0 (initialWindow d)).1 i) _ (by fun_prop)
  b i := liftRow (fun z => (z.2 n (initialWindow d)).1 (i-n)) _ (by fun_prop)
  h i := realW (r := fun z : Data => z.1 (i+1)) (by fun_prop)
  fa _ hz := hz.finA
  fb _ hz := hz.finB

lemma measurable_version (d : Time) (n : ℕ) (b : ℝ) :
    ∃ g : Data → ℝ, Measurable g ∧ ∀ z, BoundedRows (extract d n z) →
      g z = generator (extract d n z) b := by
  let W := reader d n
  have hb : Measurable (fun _ : Data => b) := measurable_const
  let B := W.baseW hb
  let L := W.lastW hb
  let F := fun i => (W.up i).baseW hb
  refine ⟨fun z => (∑' i, ((L i).valR z - B.valR z)) -
      ∑' i, ((F i).valR z - B.valR z),?_,?_⟩
  · exact (Measurable.tsum fun i => (L i).val_meas.sub B.val_meas).sub
      (Measurable.tsum fun i => (F i).val_meas.sub B.val_meas)
  intro z hz
  unfold generator
  exact congrArg₂ (· - ·)
    (tsum_congr fun i => congrArg₂ (· - ·) ((L i).val_eq z hz).symm (B.val_eq z hz).symm)
    (tsum_congr fun i => congrArg₂ (· - ·) ((F i).val_eq z hz).symm (B.val_eq z hz).symm)

def dataAt (x : Counts) (s : Time) (l : ℤ) : Data :=
  (fun i => AnchorTest.free x s (i+l),fun i w => anchorField 1 x i (moveWindow s w))

lemma decode_best {x : Counts} (hx : good x) (hp : AnchorPaths) {s t : Time} (h : s ≤ t)
    (i j : ℤ) : decode ((best 1 x full s t i j).unbotD (-1)) = best 1 x full s t i j := by
  by_cases e : best 1 x full s t i j = ⊥
  · simp [e,decode]
  rw [← read_point hp hx h] at e ⊢
  obtain ⟨v,p,eq,_,⟨k,_,rfl⟩,_⟩ := Sh.Vacancy.attained hx _ e
  have h0 : 0 ≤ (point j).offer k + Anchor.pay p := by simp [point,Anchor.pay]
  rw [eq,WithBot.unbotD_coe,decode,ite_eq_left h0]

lemma read_data {x : Counts} (hx : good x) (hp : AnchorPaths) {s t : Time}
    (h : s ≤ t) (n : ℕ) (l : ℤ) :
    extract (t-s) n (dataAt x s l) =
      { field x t s n with H := fun i => ↑(AnchorTest.free x s (i+1+l)) } := by
  unfold extract field Sh.Vacancy.rows
  congr 1 <;> funext i <;>
    simp [dataAt,anchorField,pairValue,moveWindow,initialWindow,add_tsub_cancel_of_le h,
      decode_best hx hp h,read_point hp hx h,add_sub_cancel]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : Time} {n : ℕ}

lemma data_law (hl : AnchorLayer.{u}) (hN : Clocks P N) (s : Time) (l : ℤ) :
    IdentDistrib (fun ω => dataAt (N ω) s l) (fun ω => dataAt (N ω) s 0) P P := by
  let future := fun ω i w => anchorField 1 (N ω) i (moveWindow s w)
  let past := fun (k : ℤ) ω i => AnchorTest.free (N ω) s (i+k)
  have h := (hl.2.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 s
  have hi (k : ℤ) : IndepFun (past k) future P := by
    let pick := fun z : Counts × (ℤ → {w : Cell.Window // w.val.2 ≤ s} →
        (ℤ → ℝ) × (Cell.EndFixed → ℝ → ℝ)) =>
      fun i : ℤ => (z.2 (i+k) ⟨initialWindow s,le_rfl⟩).2 .output 0
    exact h.1.comp (show Measurable pick by fun_prop) measurable_snd
  have hf : AEMeasurable future P := h.2.aemeasurable_fst.snd
  have hs : IdentDistrib (past l) (past 0) P P := by
    let scores := fun X : AnchorField => fun i => (X i (initialWindow s)).2 .output 0
    simpa only [Function.comp_def,past,scores,add_zero,shift,anchorField,AnchorTest.free] using
      ((hl.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 l).comp
        (show Measurable scores by fun_prop)
  exact hs.prodMk (.refl hf) (hi l) (hi 0)

lemma data_gain {x : Counts} (hx : good x) (hp : AnchorPaths) (h : s ≤ t)
    (hn : 1 ≤ n) (a l : ℤ) :
    let D := extract (t-s) n (dataAt x s l)
    BoundedRows D ∧ generator D a =
      gainAt (arrival x t s n a) (fun i => AnchorTest.free x s (i+l)) := by
  rw [read_data hx hp h]
  let E : Rows := { field x t s n with H := fun i => ↑(AnchorTest.free x s (i+1+l)) }
  have hb := bounded hx h n
  have he : BoundedRows E := ⟨hb.finA,hb.finB,hb.reached,fun j => by simp [E]⟩
  refine ⟨he,?_⟩
  have ho : Sorted E a := sorted hx h hn _
  have eq : shifted E = fun i => AnchorTest.free x s (i+l) := by
    funext i; simp [shifted,E]
  change generator E a = _
  rw [generator_gain he ho,eq,← read_board hp hx h]
  rfl

def priceAt (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (a : ℤ) (r : ℝ) :=
  ∫⁻ ω, ENNReal.ofReal
    (gainAt (arrival (N ω) t r.toNNReal n a) (AnchorTest.free (N ω) r.toNNReal)) ∂P

lemma shift_price (H : Inputs.{u}) (hN : Clocks P N) (h : s ≤ t)
    (hn : 1 ≤ n) (a : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (generator (field (N ω) t s n) a) ∂P) =
      priceAt P N t n a s := by
  obtain ⟨g,hg,eg⟩ := measurable_version (t-s) n a
  have e := ((data_law H.layer hN s (-1)).comp hg.ennreal_ofReal).lintegral_eq
  refine Eq.trans (lintegral_congr_ae ?_) (e.trans (lintegral_congr_ae ?_))
  · filter_upwards [H.layer.1.2 Ω P N hN] with ω hw
    obtain ⟨hb,hv⟩ := data_gain hw.1 H.paths h hn a (-1)
    change ENNReal.ofReal _ = ENNReal.ofReal (g _)
    rw [eg _ hb,hv,generator_gain (bounded hw.1 h n) (sorted hw.1 h hn _),
      shift_field H.paths hw.1,read_board H.paths hw.1 h]
    rfl
  · filter_upwards [H.layer.1.2 Ω P N hN] with ω hw
    obtain ⟨hb,hv⟩ := data_gain hw.1 H.paths h hn a 0
    simp only [Function.comp_apply,eg _ hb,hv,add_zero,Real.toNNReal_coe]

end TetrominoDeposition.Sh.AnchorMoment.Hole
