/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/Sites.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Sh.UprightContactMomentsClosure
public import TetrominoDeposition.Sh.UprightPathsProof
public import TetrominoDeposition.Sh.UprightPathsProofTrace
public import TetrominoDeposition.Sh.UprightContacts.Replay.Range
public import TetrominoDeposition.Sh.UprightContacts.Core.ReaderPeak
public import TetrominoDeposition.Sh.UprightContacts.Core.GridPolynomial
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Card
import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical
open Cell (initialWindow Window)

universe u

def CountMoments (lam : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
      let Z := fun ω => count (N ω) t r h
      (∀ᵐ ω ∂P, (sites (N ω) t r h).Finite) ∧ AEMeasurable Z P ∧
      Integrable (fun ω => (Z ω : ℝ) ^ q) P ∧
      (∫ ω, (Z ω : ℝ) ^ q ∂P) ≤ C q * Real.exp (C q * h ^ (1 - lam))

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {t r : Time} {h : ℝ} {i : ℤ}

def ageWindow (t r : Time) : Window := ⟨(t-r,t),tsub_le_self⟩

lemma sites_mono (n : Counts) (t r : Time) : Monotone (sites n t r) := by
  intro a b hab i hi
  exact (WithBot.coe_le_coe.mpr (sub_le_sub_left hab _)).trans hi

lemma reached (hi : i ∈ sites n t r h) : best (3/4) n full (t-r) t i 0 ≠ ⊥ := by
  intro e
  simp only [sites, mem_ofPred_eq, e, WithBot.bot_add] at hi
  exact not_le.mpr (WithBot.bot_lt_coe _) hi

lemma sites_finite (hm : PathMaxima) (hn : good n) (t r : Time) (h : ℝ) :
    (sites n t r h).Finite := by
  have hf := ((hm (3/4) (by constructor <;> norm_num)).2 n hn full).2 (t-r) t tsub_le_self 0
  exact hf.1.subset fun _ hi => reached hi

lemma count_mono (hm : PathMaxima) (hn : good n) (t r : Time) :
    Monotone (count n t r) := by
  intro a b hab
  exact ncard_le_ncard (sites_mono n t r hab) (sites_finite hm hn t r b)

lemma paid_distance (hw : WordLaw) (hm : PathMaxima) (hn : good n)
    {v : ℝ} (hv : best (3/4) n full (t-r) t i 0 = ↑v) : |(i : ℝ)| ≤ 2 * v := by
  have hf := ((hm (3/4) (by constructor <;> norm_num)).2 n hn full).2 (t-r) t tsub_le_self 0
  obtain ⟨cs,hcs⟩ := ((hf.2.2.1 i).2.1 v |>.mp hv).1
  obtain ⟨_,hd,hv',_⟩ := (hw (3/4) (by constructor <;> norm_num)).2 _ _ _ _ _ _ _ _ hcs
  rw [sub_zero] at hd
  have hh : |(i : ℝ)| ≤ cs.length := by exact_mod_cast hd
  linarith [abs_nonneg (i:ℝ)]

/-- The missing value -1 can be tested separately from a reached zero score. -/
lemma mem_sites_iff (hw : WordLaw) (hm : PathMaxima) (hn : good n) :
    i ∈ sites n t r h ↔
      0 ≤ pairValue (3/4) n (ageWindow t r) i 0 ∧
      BarTest.free n t 0 - h ≤ pairValue (3/4) n (ageWindow t r) i 0 + BarTest.free n (t-r) i := by
  by_cases he : best (3/4) n full (t-r) t i 0 = ⊥
  · simp [sites,pairValue,ageWindow,he]
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp he
  have h0 : 0 ≤ v := by linarith [paid_distance hw hm hn hv.symm,abs_nonneg (i:ℝ)]
  simp [sites,BarTest.free,pairValue,ageWindow,← hv,h0,← WithBot.coe_add]

lemma count_meas (hw : WordLaw) (hm : PathMaxima) (ha : AnchorReader.{u})
    (hc : Clocks P N) (t r : Time) (h : ℝ) :
    AEMeasurable (fun ω => count (N ω) t r h) P := by
  obtain ⟨read,me,he⟩ := ha.1 (3/4) (by constructor <;> norm_num)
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
  simp only [mem_ofPred_eq,Z,Y,he _ hω.1 hω.2,anchorField,zero_add,BarTest.free]

/-- Every move earns three quarters. Twice the untilted score of the prefix dominates
the distance, even for paths with an arbitrary continuation. -/
lemma count_score (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hd : Cell.exactDepth n) (t r : Time) (h : ℝ) :
    (count n t r h : ℝ) ≤ 1 + 2 * (2 * score (3/4) n full 0 (ageWindow t r) .output 0) := by
  let X := 2 * score (3/4) n full 0 (ageWindow t r) .output 0
  have hx := (hs (3/4) (by constructor <;> norm_num) n hn full 0 (ageWindow t r) 0).2 hd .output
  have hX : 0 ≤ X := mul_nonneg (by norm_num) hx.2.1
  have sub : sites n t r h ⊆ Icc (-(⌊X⌋ : ℤ)) ⌊X⌋ := by
    intro i hi
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (reached hi)
    have hv' : v ≤ score (3/4) n full 0 (ageWindow t r) .output 0 := hx.1.2 ⟨i,v,by
      simpa only [ageWindow,Cell.EndFixed.start,Cell.EndFixed.finish,zero_add] using hv.symm,
      by simp⟩
    have hb : |(i : ℝ)| ≤ X := (paid_distance hw hm hn hv.symm).trans (by unfold X; gcongr)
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
  have hf := ((hm (3/4) (by constructor <;> norm_num)).2 n hn full).2 t t le_rfl 0
  ext j
  by_cases hj : j = 0
  · subst j
    simp [sites, (hf.2.2.1 0).2.2, hh]
  · simp [sites, (hf.2.2.1 j).2.2, hj]

lemma count_zero (hm : PathMaxima) (hn : good n) (t : Time) (hh : 0 ≤ h) :
    count n t 0 h = 1 := by
  rw [count,sites_zero hm hn t hh,ncard_singleton]

end TetrominoDeposition.Sh.UprightSpatial.Positions
