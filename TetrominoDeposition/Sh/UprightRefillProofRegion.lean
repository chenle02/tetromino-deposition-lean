/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. The closed cylinder on translated axes. Keep the
departure site at each time face. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFilmTests
public import TetrominoDeposition.Shells.AxisShift.Quiet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies RecordZ)
open Cell.Chord (Film frames flags)
variable {μ : Measure Film} [IsProbabilityMeasure μ]
  {X Y Z : AxisZ} {m f n : Counts} {Q : Box} {s : ℝ} {z : ℤ}

def lo (Q : Box) (s : ℝ) : ℝ := Q.b.1 - 6*Q.r - Q.d.H + s
def hi (Q : Box) (s : ℝ) : ℝ := Q.b.1 + 6*Q.r - Q.d.H + s
def sites (Q : Box) (z : ℤ) : Set ℤ := siteWindow ((Q.b.2:ℝ)-z) (Q.D * Q.W)
def exchange (Q : Box) (s : ℝ) (z : ℤ) := swapBox (lo Q s) (hi Q s) (sites Q z)
def filled (Q : Box) (s : ℝ) (z : ℤ) (X Y : AxisZ) := (exchange Q s z (X,Y)).1

lemma region (Q : Box) (s : ℝ) (z i : ℤ) (t : Time) :
    Q.inside 0 ((Q.d.H:ℝ)-t) (i+z) ↔
      -(t:ℝ)+s ∈ Icc (lo Q s) (hi Q s) ∧ i ∈ sites Q z := by
  simp only [Box.inside,abs_le,sites,siteWindow,mem_ofPred_eq,mem_Icc,lo,hi,Int.cast_add]
  constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> constructor
  · constructor <;> linarith
  · constructor <;> linarith [h3.1,h3.2]
  · constructor <;> linarith
  · constructor <;> linarith [h3.1,h3.2]

def Silent (Q : Box) (s : ℝ) (X : AxisZ) : Prop :=
  (∀ k, ¬ Launch X (lo Q s) k) ∧ (∀ k, ¬ Launch X (hi Q s) k)

lemma silent_ae (hm : MarkedClocks 1 μ frames flags) (Q : Box) (s : ℝ) :
    ∀ᵐ p ∂μ.prod μ, Silent Q s (read p) := by
  filter_upwards [AxisShift.quiet_pair hm (lo Q s),AxisShift.quiet_pair hm (hi Q s)]
    with p hl hr
  exact ⟨hl.2,hr.2⟩

lemma closed {a b : ℝ} (hab : a ≤ b) (F : Set ℤ) (h : Safe X Y)
    (hx : (∀ k, ¬ Launch X a k) ∧ (∀ k, ¬ Launch X b k))
    (hy : (∀ k, ¬ Launch Y a k) ∧ (∀ k, ¬ Launch Y b k)) (t : ℝ) (k : Cell.Tag) :
    Launch (fillBox a b F X Y) t k ↔
      if t ∈ Icc a b ∧ k.1 ∈ F then Launch Y t k else Launch X t k := by
  rw [fill_launch hab F h]
  by_cases ht : InSpan a b t ∧ k.1 ∈ F
  · rw [ite_eq_left ht,ite_eq_left ⟨ht.1.mem,ht.2⟩]
  rw [ite_eq_right ht]
  split
  · next he =>
      rcases he.1.1.eq_or_lt with rfl|hl
      · simp only [hx.1 k,hy.1 k]
      rcases he.1.2.eq_or_lt with rfl|hr
      · simp only [hx.2 k,hy.2 k]
      exact (ht ⟨inSpan_of ⟨hl,hr⟩,he.2⟩).elim
  · rfl

lemma Sees.launch (hx : Sees s z n X) (hn : regular n) (t : Time) (i : ℤ) (e : Bool) :
    Launch X (-(t:ℝ)+s) (i,e) ↔ ring n (i+z) t ∧ true = e :=
  (hx _ (neg_nonpos.mpr t.2) _ _).trans (launch_pre hn t _ _)

lemma Sees.same (hx : Sees s z n X) (hn : regular n) (hn' : regular m)
    (he : ∀ i t, ring n i t ↔ ring m i t) : Sees s z m X := by
  intro t ht i e
  let u := (-t).toNNReal
  have hu : t = -(u:ℝ) := by rw [show (u:ℝ) = -t from Real.coe_toNNReal _ (by linarith),neg_neg]
  rw [hu,hx.launch hn,launch_pre hn',he]

end TetrominoDeposition.Sh.Upright.Refill.Films
