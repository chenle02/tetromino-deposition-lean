/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SpliceLaw
public import TetrominoDeposition.Sh.AnchorCylinder.Extension

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open LocalPrice

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {Q : Box}

def low (Q : Box) : ℝ := Q.b.1 - 6*Q.r - Q.d.T
def high (Q : Box) : ℝ := Q.b.1 + 6*Q.r - Q.d.T
def fullStrip (Q : Box) (N : Ω → Counts) := LocalPrice.strip N (low Q) (high Q)

lemma strip_mem (Q : Box) (v : Time) :
    -(v:ℝ) ∈ Icc (low Q) (high Q) ↔ |(Q.d.T:ℝ)-v-Q.b.1| ≤ 6*Q.r := by
  rw [mem_Icc,abs_le,low,high]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- On one and the same sample pair, draw the finite cylinder and
also the full time strip. Only the second draw is used to test
connections allowed to leave the spatial window. -/
theorem fillings (hc : Clocks P N) (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) :
    Measurable (fullStrip Q N) ∧ (P.prod P).map (fullStrip Q N) = P.map N ∧
    ∀ᵐ x ∂P, ∀ᵐ y ∂P, ∃ n, Q.Filled (N x) (N y) n ∧
      Splice (fullStrip Q N (x,y)) (N x) (N y) (low Q) (high Q) ∧
      Agrees Q n (fullStrip Q N (x,y)) := by
  have hs : low Q ≤ high Q := by unfold low high; linarith
  have ht : high Q ≤ 0 := by unfold high; linarith only [hz.2,hr]
  let J := siteWindow Q.b.2 (Q.D*Q.W)
  obtain ⟨hm,hl,hf⟩ := strip_law hc hs ht
  have hu := (swap_law hc J (Real.toNNReal_mono (neg_le_neg hs))).2
  refine ⟨hm,hl,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (hf.and hu)] with x hx
  filter_upwards [hx] with y hy
  let w := (x,y)
  obtain ⟨hw,hv⟩ := hy
  let n := swapAt N J (-high Q).toNNReal (-low Q).toNNReal w
  have hfill : Q.Filled (N w.1) (N w.2) n := by
    refine ⟨hv.2.2.1,fun i v => ?_⟩
    have hiff : i ∈ J ∧ v ∈ Icc (-high Q).toNNReal (-low Q).toNNReal ↔
        Q.inside 0 ((Q.d.T:ℝ)-v) i := by
      rw [reverse_mem ht hs,strip_mem,Box.inside,add_zero,and_comm]
      rfl
    simpa only [hiff,n] using hv.2.2.2 i v
  refine ⟨n,hfill,hw,?_⟩
  intro i v hv'
  change ring n i v ↔ ring (LocalPrice.strip N (low Q) (high Q) w) i v
  rw [hfill.2,hw.2.2.2]
  simp only [strip_mem,w]
  by_cases hh : |(Q.d.T:ℝ)-v-Q.b.1| ≤ 6*Q.r
  · simp only [Box.inside,add_zero,hh,hv' hh,and_self,ite_true]
  simp only [Box.inside,hh,false_and,ite_false]

end TetrominoDeposition.Sh.AnchorCylinder
