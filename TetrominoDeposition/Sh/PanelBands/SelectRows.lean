/-
Le Chen. Square V.3, reading local lists of rational covering weights. Book, Chapter 20.
Adapted from Mix.Interior.LightReads and Shells.Interior.BandRead.
-/
module

public import TetrominoDeposition.Sh.PanelBands.SelectStamp
public import TetrominoDeposition.Sh.PanelBands.Box
import TetrominoDeposition.Shells.Interior.BandLabels

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.PanelBands.Select

open Cell (AxisZ)
open Graphical Shells Anchor AnchorPanel
open Shells.Interior (round_weights scriptBand)
open Shells.Diameter (Script read_site)

variable {a b v d : ℝ} {J : Set ℤ} {n m : Counts} {k : ℕ}

/-- A finite list with its exact rational weights. Entries may repeat. -/
abbrev Row := (l : ℕ) × (Fin l → Token × ℤ × ℚ)

def total (r : Row) : ℝ := ∑ j, ((r.2 j).2.2 : ℝ)

def collected (a b : ℝ) (J : Set ℤ) (r : Row) (X : AxisZ) (p : History) : ℝ :=
  ∑ j, if p.site (cut a b J (r.2 j).1 X) = (r.2 j).2.1 then ((r.2 j).2.2 : ℝ) else 0

def tested (a b v d : ℝ) (J : Set ℤ) (n : Counts) (r : Row) : Prop :=
  (∀ j, (r.2 j).2.1 ∈ J ∧ (0:ℝ) ≤ (r.2 j).2.2) ∧
    ∀ i : Script, axis n ∈ boxSet v a b d J i →
      1 ≤ collected a b J r (axis n) (scriptBand a b i (axis n))

lemma tested_meas (a b v d : ℝ) (J : Set ℤ) (r : Row) :
    MeasurableSet {n | tested a b v d J n r} := by
  have hm (i : Script) : Measurable (fun X => collected a b J r X (scriptBand a b i X)) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have h := read_site (before a) (after b) i (cut_read a b J (r.2 j).1)
    exact Measurable.ite (h (measurableSet_singleton (r.2 j).2.1)) measurable_const measurable_const
  exact (test_const _).inter (test_forall fun i => test_imp
    (axis_meas (boxSet_meas v a b d J i)) (measurableSet_le measurable_const ((hm i).comp axis_meas)))

lemma tested_iff (hn : regular n) (r : Row) :
    tested a b v d J n r ↔
    (∀ j, (r.2 j).2.1 ∈ J ∧ (0:ℝ) ≤ (r.2 j).2.2) ∧
      ∀ p, BoxCrossing v a b d J (axis n) p → 1 ≤ collected a b J r (axis n) p := by
  refine and_congr_right fun _ => ⟨fun h p hp => ?_,fun h i hi =>
    h _ (boxSet_sound (axis_regular hn) hi)⟩
  obtain ⟨i,hi,rfl⟩ := (boxCrossing_iff (axis_regular hn)).mp hp
  exact h i hi

lemma persists (ha : a < b) (hb : b ≤ 0) (hm : regular m) (hn : regular n)
    (he : ∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u))
    {p : History} (hp : BoxCrossing v a b d J (axis m) p) :
    BoxCrossing v a b d J (axis n) p := by
  have hs : Span (before a) (after b) := by
    refine ⟨.inl rfl,.inr (.inl rfl),Prod.Lex.le_iff.mpr (.inl ha),?_⟩
    simp only [post,NNReal.coe_zero,neg_zero]
    rcases hb.eq_or_lt with rfl|h
    · exact le_rfl
    · exact Prod.Lex.le_iff.mpr (.inl h)
  refine ⟨⟨transfer hm hn hs hp.1.1 ?_,hp.1.2⟩,hp.2⟩
  intro u hl hr
  have hc := on_path hp.1.1 (show IsLayer none (pre u) from .inl rfl)
    ⟨hl,(pre_le_post u).trans hr⟩
  exact he _ (hp.2 _ hc) u ⟨Prod.Lex.monotone_fst _ _ hl,Prod.Lex.monotone_fst _ _ hr⟩

lemma tested_local (ha : a < b) (hb : b ≤ 0) (hm : regular m) (hn : regular n)
    (he : ∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u)) (r : Row) :
    tested a b v d J m r ↔ tested a b v d J n r := by
  have hp (p : History) : BoxCrossing v a b d J (axis m) p ↔ BoxCrossing v a b d J (axis n) p :=
    ⟨persists ha hb hm hn he,persists ha hb hn hm fun z hz u hu => (he z hz u hu).symm⟩
  have hc := moment_local (axis_regular hm) (axis_regular hn) (launches_local hm hn hb he)
  rw [tested_iff hm,tested_iff hn]
  simp only [hp,collected,cut,hc]
  rfl

lemma tested_of_light (hn : regular n) (hJ : J.Finite) (h : Light a b v d J (axis n) k) :
    ∃ r, tested a b v d J n r ∧ total r < k := by
  obtain ⟨l,c,i,w,hc,hw,hp⟩ := h
  choose s hs using fun j => cut_exists (axis_regular hn) hJ (hc j).1
  obtain ⟨q,hq,hk⟩ := round_weights w hw
  let r : Row := ⟨l,fun j => (s j,i j,q j)⟩
  refine ⟨r,(tested_iff hn r).mpr ⟨fun j => ⟨(hc j).1.1,(hc j).2.trans (hq j)⟩,?_⟩,hk⟩
  intro p h
  refine (hp p h).trans (Finset.sum_le_sum fun j _ => ?_)
  change _ ≤ if p.site (cut a b J (s j) (axis n)) = i j then (q j:ℝ) else 0
  rw [hs j]
  split
  · exact hq j
  · exact le_rfl

/-- If needed, put unit mass at every site on the first face. -/
lemma tested_exists (hn : regular n) (hJ : J.Finite) (a b v d : ℝ) :
    ∃ r, tested a b v d J n r := by
  let : Fintype J := hJ.fintype
  let e := (Fintype.equivFin J).symm
  let r : Row := ⟨Fintype.card J,fun j => ((false,none),(e j).1,1)⟩
  refine ⟨r,(tested_iff hn r).mpr ⟨fun j => ⟨(e j).2,by simp [r]⟩,?_⟩⟩
  intro p hp
  have h := hp.1.1
  have hl := h.1.2.2.1
  rw [h.2.1,h.2.2] at hl
  have hi := hp.2 _ (on_path h (show IsLayer none (before a) from .inl rfl) ⟨le_rfl,hl⟩)
  obtain ⟨j,hj⟩ := e.surjective ⟨_,hi⟩
  unfold collected
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ j))
  · simp [r,cut,moment,hj]
  · simp only [r,Rat.cast_one]
    split <;> simp

def readRow (a b : ℝ) (J : Set ℤ) (n : Counts) (r : Row) : Weights :=
  (r.1,fun j => if h : j < r.1 then
    let x := r.2 ⟨j,h⟩
    (moment a b J x.1 (axis n),x.1.1,x.2.1,(x.2.2:ℝ)) else (0,false,0,0))

lemma readRow_meas (a b : ℝ) (J : Set ℤ) (r : Row) :
    Measurable (fun n => readRow a b J n r) := by
  refine measurable_const.prodMk (Measurable.of_eval fun j => ?_)
  by_cases h : j < r.1
  · simp only [dite_eq_left h]
    exact ((moment_meas _ _ _ _).comp axis_meas).prodMk measurable_const
  · simp only [dite_eq_right h]
    exact measurable_const

lemma readRow_local (hm : regular m) (hn : regular n) (hb : b ≤ 0)
    (he : ∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u)) (r : Row) :
    readRow a b J m r = readRow a b J n r := by
  have h := moment_local (axis_regular hm) (axis_regular hn) (launches_local hm hn hb he)
  simp only [readRow,h]

lemma readRow_mass (a b : ℝ) (J : Set ℤ) (n : Counts) (r : Row) :
    mass (readRow a b J n r) = total r := by
  rw [mass,← Fin.sum_univ_eq_sum_range]
  simp [readRow,AnchorPanel.weight,total]
  rfl

lemma readRow_covers (hn : regular n) (hb : b ≤ 0) (hJ : J.Finite) {r : Row}
    (h : tested a b v d J n r) : Covers n a b v d J (readRow a b J n r) := by
  obtain ⟨hf,hc⟩ := (tested_iff hn r).mp h
  constructor
  · intro j hj
    change j < r.1 at hj
    have h₁ := cut_vertex (a := a) hn hb hJ (r.2 ⟨j,hj⟩).1 (hf ⟨j,hj⟩).1
    simpa only [readRow,face,site,AnchorPanel.weight,dite_eq_left hj,cut] using
      And.intro h₁ (hf ⟨j,hj⟩).2
  · intro p hp hJ' hd
    rw [← Fin.sum_univ_eq_sum_range]
    refine (hc p ⟨⟨hp,hd⟩,hJ'⟩).trans_eq ?_
    simp [readRow,face,site,AnchorPanel.weight,collected,cut]
    rfl

end TetrominoDeposition.Sh.PanelBands.Select
