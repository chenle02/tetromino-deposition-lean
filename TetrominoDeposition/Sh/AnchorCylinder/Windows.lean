/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Layers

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

open Shells.Diameter
open scoped Topology

namespace Observe
variable {Q : Box} {n : Counts} {p q : History} {w : ℝ}

/-- Adapted from Shells.Interior.cyl_gap. In the age coordinate the meeting interval is open and
its length is fixed. -/
lemma windows {a b l : ℝ} (hl : 0 < l) (d : Data) :
    (∀ x : ℝ, a ≤ x → x+l ≤ b → ∃ c, p.MeetsAt q none c ∧ age d c ∈ Ioo x (x+l)) ↔
      ∃ j : ℕ, ∀ r : ℚ, (r:ℝ) ∈ Icc a b → (r:ℝ)+l-1/(j+1:ℝ) ≤ b →
        ∃ c, p.MeetsAt q none c ∧ age d c ∈ Ioo (r:ℝ) ((r:ℝ)+l-1/(j+1:ℝ)) := by
  constructor
  · intro h
    by_contra! hn
    choose r hr hb hn' using hn
    obtain ⟨x,hx,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
      (x := fun j => (r j:ℝ)) hr
    have hd : Tendsto (fun j => 1/((φ j:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hw := (ht.add_const l).sub hd
    rw [sub_zero] at hw
    have hu : x+l ≤ b := le_of_tendsto hw (Eventually.of_forall fun j => hb (φ j))
    obtain ⟨c,hm,h₁,h₂⟩ := h x hx.1 hu
    obtain ⟨j,hi,hj⟩ := ((ht.eventually (gt_mem_nhds h₁)).and
      (hw.eventually (lt_mem_nhds h₂))).exists
    exact hn' (φ j) c hm ⟨hi,hj⟩
  rintro ⟨j,h⟩ x hx hz
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (show x < min (x+l) (x+1/((j:ℝ)+1)) by
    exact lt_min (by linarith) (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hd : (r:ℝ)+l-1/((j:ℝ)+1) ≤ x+l := by linarith
  obtain ⟨c,hm,ht,hv⟩ := h r ⟨hx.trans h₁.le,h₃.le.trans hz⟩ (hd.trans hz)
  exact ⟨c,hm,h₁.trans ht,hv.trans_le hd⟩

def Check (Q : Box) (n : Counts) (w : ℝ) (p q : History) : Prop :=
  Trace Q.d n Q.b.1 (4.5*Q.r) p q (fun x y => |(x:ℝ)-y| ≤ w*Q.W) ∧
    ∃ j : ℕ, ∀ r : ℚ, (r:ℝ) ∈ Icc (Q.b.1-4.5*Q.r) (Q.b.1+4.5*Q.r) →
      (r:ℝ)+Q.r/100-1/(j+1:ℝ) ≤ Q.b.1+4.5*Q.r →
      Meet Q.d n p q r ((r:ℝ)+Q.r/100-1/(j+1:ℝ))

lemma check_iff (hr : 0 < Q.r) (ha : Active Q.d Q.r Q.b) (hn : good n)
    (hp : path n (pre Q.d.T) (post 0) p) (hq : path n (pre Q.d.T) (post 0) q) :
    Check Q n w p q ↔ Pass Q w p q := by
  unfold Check Pass
  rw [trace_iff hn hp.1 hq.1,windows (by positivity : 0 < Q.r/100)]
  refine and_congr Iff.rfl (exists_congr fun j => forall_congr' fun r =>
    forall_congr' fun h => forall_congr' fun _ => ?_)
  exact meet_iff (by linarith [ha.1,h.1]) hn hp hq

end Observe

end TetrominoDeposition.Sh.AnchorCylinder
