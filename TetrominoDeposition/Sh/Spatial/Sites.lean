/-
Le Chen. Basic facts for the count at a fixed physical cut. Only the definitions, U2
and Q0 are used.
-/
module

public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorTarget
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Card
import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow Window)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {t r : Time} {h : ℝ} {i : ℤ}

def ageWindow (t r : Time) : Window := ⟨(t-r,t),tsub_le_self⟩

lemma sites_mono (n : Counts) (t r : Time) : Monotone (sites n t r) := by
  intro a b hab i hi
  exact (WithBot.coe_le_coe.mpr (sub_le_sub_left hab _)).trans hi

lemma reached (hi : i ∈ sites n t r h) : best 1 n full (t-r) t i 0 ≠ ⊥ := by
  intro e
  simp only [sites, mem_ofPred_eq, e, WithBot.bot_add] at hi
  exact not_le.mpr (WithBot.bot_lt_coe _) hi

lemma sites_finite (hm : PathMaxima) (hn : good n) (t r : Time) (h : ℝ) :
    (sites n t r h).Finite := by
  have hf := ((hm 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 (t-r) t tsub_le_self 0
  exact hf.1.subset fun _ hi => reached hi

lemma count_mono (hm : PathMaxima) (hn : good n) (t r : Time) :
    Monotone (count n t r) := by
  intro a b hab
  exact ncard_le_ncard (sites_mono n t r hab) (sites_finite hm hn t r b)

lemma paid_distance (hw : WordLaw) (hm : PathMaxima) (hn : good n)
    {v : ℝ} (hv : best 1 n full (t-r) t i 0 = ↑v) : |(i : ℝ)| ≤ v := by
  have hf := ((hm 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 (t-r) t tsub_le_self 0
  obtain ⟨cs,hcs⟩ := ((hf.2.2.1 i).2.1 v |>.mp hv).1
  obtain ⟨_,hd,hv',_⟩ := (hw 1 ⟨zero_le_one,le_rfl⟩).2 _ _ _ _ _ _ _ _ hcs
  rw [sub_zero] at hd
  rw [one_mul] at hv'
  exact le_trans (by exact_mod_cast hd) hv'

/-- The missing value -1 can be tested separately from a reached zero score. -/
lemma mem_sites_iff (hw : WordLaw) (hm : PathMaxima) (hn : good n) :
    i ∈ sites n t r h ↔
      0 ≤ pairValue 1 n (ageWindow t r) i 0 ∧
      AnchorTest.free n t 0 - h ≤ pairValue 1 n (ageWindow t r) i 0 + AnchorTest.free n (t-r) i := by
  by_cases he : best 1 n full (t-r) t i 0 = ⊥
  · simp [sites,pairValue,ageWindow,he]
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp he
  have h0 := (abs_nonneg _).trans (paid_distance hw hm hn hv.symm)
  simp [sites,pairValue,ageWindow,← hv,h0,← WithBot.coe_add]

lemma count_meas (hw : WordLaw) (hm : PathMaxima) (ha : AnchorReader.{u})
    (hc : Clocks P N) (t r : Time) (h : ℝ) :
    AEMeasurable (fun ω => count (N ω) t r h) P := by
  obtain ⟨read,me,he⟩ := ha.1 1 ⟨zero_lt_one,le_rfl⟩
  let Y := fun (w : Window) (ω : Ω) => read (w,N ω)
  have my : ∀ w, Measurable (Y w) := fun _ => me.comp (measurable_const.prodMk hc.1)
  let Z := fun (ω : Ω) (i : ℤ) =>
    0 ≤ (Y (ageWindow t r) ω 0).1 i ∧
    (Y (initialWindow t) ω 0).2 .output 0 - h ≤
      (Y (ageWindow t r) ω 0).1 i + (Y (initialWindow (t-r)) ω i).2 .output 0
  have mz : Measurable Z := by
    refine Measurable.of_eval fun i => measurableSet_setOfPred.mp ?_
    unfold Z
    rw [ofPred_and]
    apply MeasurableSet.inter
    · apply measurableSet_le <;> fun_prop
    · apply measurableSet_le <;> fun_prop
  refine (measurable_ncard.comp
    (MeasurableEquiv.setOfPred.measurable.comp mz)).aemeasurable.congr ?_
  filter_upwards [ha.2 Ω P N hc] with ω hω
  change {i | Z ω i}.ncard = (sites (N ω) t r h).ncard
  congr 1
  ext i
  rw [mem_sites_iff hw hm hω.1]
  simp only [mem_ofPred_eq,Z,Y,he _ hω.1 hω.2,anchorField,zero_add,AnchorTest.free]

/-- Every move earns one. The untilted score of the prefix dominates
the distance, even for paths with an arbitrary continuation. -/
lemma count_score (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hd : Cell.exactDepth n) (t r : Time) (h : ℝ) :
    (count n t r h : ℝ) ≤ 1 + 2 * score 1 n full 0 (ageWindow t r) .output 0 := by
  let X := score 1 n full 0 (ageWindow t r) .output 0
  have hx := (hs 1 ⟨zero_le_one,le_rfl⟩ n hn full 0 (ageWindow t r) 0).2 hd .output
  have hX : 0 ≤ X := hx.2.1
  have sub : sites n t r h ⊆ Icc (-(⌊X⌋ : ℤ)) ⌊X⌋ := by
    intro i hi
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (reached hi)
    have hv' : v ≤ X := hx.1.2 ⟨i,v,by
      simpa only [ageWindow,Cell.EndFixed.start,Cell.EndFixed.finish,zero_add] using hv.symm,
      by simp⟩
    have hb : |(i : ℝ)| ≤ X := (paid_distance hw hm hn hv.symm).trans hv'
    have hi' : |i| ≤ ⌊X⌋ := Int.le_floor.mpr (by simpa using hb)
    exact abs_le.mp hi'
  have cap := ncard_le_ncard sub (finite_Icc _ _)
  rw [Set.ncard_Icc,Int.card_Icc] at cap
  have nf := Int.floor_nonneg.mpr hX
  have hi : (count n t r h : ℤ) ≤ 1 + 2 * ⌊X⌋ := by unfold count; omega
  have hi' : (count n t r h : ℝ) ≤ 1 + 2 * (⌊X⌋ : ℝ) := by exact_mod_cast hi
  exact hi'.trans (by gcongr; exact Int.floor_le X)

/-- The initial cut has only the output itself, including at time zero. -/
lemma sites_zero (hm : PathMaxima) (hn : good n) (t : Time) (hh : 0 ≤ h) :
    sites n t 0 h = {0} := by
  have hf := ((hm 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 t t le_rfl 0
  ext j
  by_cases hj : j = 0
  · subst j
    simp [sites, (hf.2.2.1 0).2.2, hh]
  · simp [sites, (hf.2.2.1 j).2.2, hj]

lemma count_zero (hm : PathMaxima) (hn : good n) (t : Time) (hh : 0 ≤ h) :
    count n t 0 h = 1 := by
  rw [count,sites_zero hm hn t hh,ncard_singleton]

end TetrominoDeposition.Sh.AnchorMoment
