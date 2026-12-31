/- Le Chen. V.1. The minimum reads only the increments on this panel. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Bin
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Sh.AnchorGrowthTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical (Time Counts Clocks)
open Anchor
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell (initialWindow)
open SlabCost (cost)
open Shells (before)

def readBin (t : Time) (i : ℤ) (n : ℕ) (x : Counts) : ℝ :=
  peakBin i n fun j => (readField 1 x j (initialWindow t)).2 .output 0

lemma readBin_meas (t : Time) (i : ℤ) (n : ℕ) : Measurable (readBin t i n) := by
  let F := fun (j : ℤ) (x : Counts) => (readField 1 x (i+j) (initialWindow t)).2 .output 0
  have h : (Finset.Icc (-(n:ℤ)) n).Nonempty :=
    ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have eq : readBin t i n = (Finset.Icc (-(n:ℤ)) n).sup' h F :=
    funext fun x => (Finset.sup'_apply (C := fun _ : Counts => ℝ) h F x).symm
  rw [eq]
  exact Finset.measurable_sup' h fun j _ => (readField_meas 1).eval.eval.snd.eval.eval

def height (N : Ω → Counts) (t : Time) (i : ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  peakBin i n fun j => anchorScore N t 0 j ω

lemma read_ae (h : Clocks P N) (t : Time) (i : ℤ) (n : ℕ) :
    (fun ω => readBin t i n (N ω)) =ᵐ[P] height N t i n := by
  filter_upwards [field_ae ⟨zero_le_one,le_rfl⟩ h] with ω hw
  unfold readBin
  rw [hw]
  rfl

lemma read_cut (s t : Time) (i : ℤ) (n : ℕ) (x : Counts) :
    readBin t i n (slabCounts s (s+t) x) = readBin t i n (Cell.elapsed s x) := by
  rw [slab_cut (le_add_of_nonneg_right (show 0 ≤ t from bot_le)),add_tsub_cancel_left]
  unfold readBin
  congr 1
  funext j
  rw [readField_cut (show (initialWindow t).val.2 ≤ t from le_rfl)]

lemma read_least (h : Clocks P N) (s t : Time) (i : ℤ) (v : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, IsLeast {x | ∃ p, path (N ω) (pre (s+t)) (pre s) p ∧
      |(p.start : ℝ) - i| ≤ R ∧ x = cost v p}
        (v*t - readBin t i ⌊R⌋₊ (slabCounts s (s+t) (N ω))) := by
  have hs : s ≤ s+t := le_add_of_nonneg_right (show 0 ≤ t from bot_le)
  filter_upwards [Cell.search_event h] with ω hw
  have he : Cell.moveWindow s (initialWindow t) = ⟨(s,s+t),hs⟩ := by
    apply Subtype.ext
    exact Prod.ext (add_zero s) rfl
  have hread : readBin t i ⌊R⌋₊ (slabCounts s (s+t) (N ω)) =
      peakBin i ⌊R⌋₊ (fun j => score 1 (N ω) full j ⟨(s,s+t),hs⟩ .output 0) := by
    rw [read_cut,readBin]
    congr 1
    funext j
    rw [readField_elapsed ⟨zero_le_one,le_rfl⟩ hw.1 hw.2,he]
    rfl
  rw [hread]
  simpa only [NNReal.coe_add,add_sub_cancel_left] using bin_least hs hw.1 hR i v

lemma local_law (h : Clocks P N) {a r : ℝ} (ha : a+r ≤ 0) (hr : 0 ≤ r) (i : ℤ)
    (v : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : Counts → ℝ, Measurable L ∧
      (∀ᵐ ω ∂P, IsLeast {x | ∃ p, path (N ω) (before a) (before (a+r)) p ∧
        |(p.start:ℝ) - i| ≤ R ∧ x = cost v p} (L (panel a r (N ω)))) ∧
      IdentDistrib (fun ω => L (panel a r (N ω))) (fun ω => v*r - height N r.toNNReal i ⌊R⌋₊ ω)
        P P := by
  let s := (-(a+r)).toNNReal
  let t := r.toNNReal
  have h₁ : (s:ℝ) = -(a+r) := Real.coe_toNNReal _ (neg_nonneg.mpr ha)
  have h₂ : (t:ℝ) = r := Real.coe_toNNReal _ hr
  have h₃ : s+t = (-a).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,h₁,h₂,Real.coe_toNNReal _ (by linarith : 0 ≤ -a)]
    ring
  have he (x : Counts) : panel a r x = slabCounts s (s+t) x := by rw [h₃]; rfl
  let L := fun x => v*r - readBin t i ⌊R⌋₊ x
  have hm : Measurable L := measurable_const.sub (readBin_meas _ _ _)
  refine ⟨L,hm,?_,law_of_read hm (cut_same h s).2 ?_ ?_⟩
  · have h₄ : pre (s+t) = before a := by
      rw [pre,NNReal.coe_add,h₁,h₂,show -(-(a+r)+r) = a by ring]
    have h₅ : pre s = before (a+r) := by rw [pre,h₁,neg_neg]
    simpa only [L,he,h₄,h₅,h₂] using read_least h s t i v hR
  · exact ae_of_all _ fun ω => by simp only [L,he,read_cut]
  · exact (read_ae h t i ⌊R⌋₊).mono fun _ hx => congrArg (v*r - ·) hx

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss
