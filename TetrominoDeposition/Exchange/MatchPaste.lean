/-
Le Chen. Pasting two clocks along a window of times, the same at all sites. For
P:tt-match, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchAxis

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Tag)

/-- The record x with the launches of y at the elapsed times in (a,b]. -/
def window (a b : ℝ≥0) (x y : RecordZ) : RecordZ := mix (fun _ => a) (fun _ => b) x y

variable {a b : ℝ≥0} {x y : RecordZ}

lemma window_jump (h : a ≤ b) (hx : Simple x) (hy : Simple y) (p : Tag) (t : ℝ≥0) :
    Jump (window a b x y) p t ↔ if a < t ∧ t ≤ b then Jump y p t else Jump x p t :=
  mix_jump (fun _ => h) hx hy p t

/-- A window of times needs no condition on common launch times. -/
theorem window_simple (h : a ≤ b) (hx : Simple x) (hy : Simple y) :
    Simple (window a b x y) := by
  refine ⟨fun p => ?_,fun p q t hp hq => ?_,fun p T => ?_⟩
  · rw [window,mix_cut (fun _ => h) x y p]
    exact (hx.channel p).cut h (hy.channel p)
  · rw [window_jump h hx hy] at hp hq
    split_ifs at hp hq
    · exact hy.apart p q t hp hq
    · exact hx.apart p q t hp hq
  · refine ((hx.finite p T).union (hy.finite p T)).subset ?_
    rintro t ⟨hT,hj⟩
    rw [window_jump h hx hy] at hj
    split_ifs at hj
    · exact .inr ⟨hT,hj⟩
    · exact .inl ⟨hT,hj⟩

lemma window_half (h : a ≤ b) (hx : Half x) (hy : Half y) : Half (window a b x y) :=
  (window_simple h (simple_of_half hx) (simple_of_half hy)).half

lemma window_meas (a b : ℝ≥0) : Measurable (uncurry (window a b)) :=
  measurable_fst.comp ((Cell.halfSwap_meas _).comp (Cell.halfSwap_meas _))

/-- Times of the strip with elapsed times (a,b] on the side e of the cut. -/
def InStrip (e : Bool) (a b : ℝ≥0) (t : ℝ) : Prop :=
  if e then (a : ℝ) < t ∧ t ≤ b else (a : ℝ) < -t ∧ -t ≤ b

/-- The clock X with the launches of Y at the times of one strip, at all sites. -/
def paste (e : Bool) (a b : ℝ≥0) (h : a ≤ b) (X Y : Clock) : Clock :=
  match e with
  | true => ⟨(window a b X.1.1 Y.1.1,X.1.2),regular_iff.mpr
      ⟨window_half h (regular_iff.mp X.2).1 (regular_iff.mp Y.2).1,(regular_iff.mp X.2).2⟩⟩
  | false => ⟨(X.1.1,window a b X.1.2 Y.1.2),regular_iff.mpr
      ⟨(regular_iff.mp X.2).1,window_half h (regular_iff.mp X.2).2 (regular_iff.mp Y.2).2⟩⟩

lemma paste_meas (e : Bool) (h : a ≤ b) : Measurable (uncurry (paste e a b h)) := by
  have m1 : Measurable fun w : Clock × Clock => w.1.1 := measurable_subtypeVal.comp measurable_fst
  have m2 : Measurable fun w : Clock × Clock => w.2.1 := measurable_subtypeVal.comp measurable_snd
  cases e
  · exact (m1.fst.prodMk ((window_meas a b).comp (m1.snd.prodMk m2.snd))).subtype_mk
  · exact (((window_meas a b).comp (m1.fst.prodMk m2.fst)).prodMk m1.snd).subtype_mk

open scoped Classical in
/-- The launches of the pasted clock: those of Y in the strip and those of X elsewhere. -/
theorem paste_launch (e : Bool) (h : a ≤ b) (X Y : Clock) (t : ℝ) (z : Tag) :
    Launch (paste e a b h X Y).1 t z ↔
      if InStrip e a b t then Launch Y.1 t z else Launch X.1 t z := by
  have hs {W : Clock} := regular_iff.mp W.2
  rw [launch_jump (paste e a b h X Y).2,launch_jump X.2,launch_jump Y.2]
  cases e
  · by_cases ht : 0 < t
    · have hn : ¬ InStrip false a b t := fun k => by
        have := k.1
        linarith [NNReal.coe_nonneg a]
      simp only [ite_eq_left ht,ite_eq_right hn,paste]
    · have h0 : 0 ≤ -t := neg_nonneg.mpr (not_lt.mp ht)
      have hi : InStrip false a b t ↔ a < (-t).toNNReal ∧ (-t).toNNReal ≤ b := by
        rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
        rfl
      simp only [ite_eq_right ht,paste,hi]
      exact window_jump h (simple_of_half hs.2) (simple_of_half hs.2) z _
  · by_cases ht : 0 < t
    · have hi : InStrip true a b t ↔ a < t.toNNReal ∧ t.toNNReal ≤ b := by
        rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
        rfl
      simp only [ite_eq_left ht,paste,hi]
      exact window_jump h (simple_of_half hs.1) (simple_of_half hs.1) z _
    · have hn : ¬ InStrip true a b t := fun k => ht (a.2.trans_lt k.1)
      simp only [ite_eq_right ht,ite_eq_right hn,paste]

end TetrominoDeposition.Exchange.Match
