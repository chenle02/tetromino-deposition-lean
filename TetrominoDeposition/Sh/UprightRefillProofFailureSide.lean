/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.FailureSide
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofKeepRange

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q R : Box} {m n : Counts} {p : Bool → History} {q q' : History}
  {v D₀ C₁ δ γ w : ℝ} {o : Cut} {J : Bool}

def away (R : Box) (side : Bool) (t : ℝ) : Prop :=
  if side then t < R.b.1 - 6*R.r else R.b.1 + 6*R.r < t

/-- A common side suffices for the two competitors. -/
def evidence (Q R : Box) (w : ℝ) (q q' : History) (side : Bool) : Prop :=
  (∃ z, Q.b.1-4.5*Q.r ≤ z ∧ z+Q.r/100 ≤ Q.b.1+4.5*Q.r ∧
    ∀ c, IsLayer none c → age Q.d c ∈ Ioo z (z+Q.r/100) →
      R.away side (age Q.d c) ∧ q.site c ≠ q'.site c) ∨
  ∃ c, band Q.d Q.b.1 (4.5*Q.r) c ∧ R.away side (age Q.d c) ∧
    w/20 * Q.W < |(q.site c:ℝ)-q'.site c|

lemma Original.on_central (ho : Q.Original o m v D₀ C₁ δ (w/40) p) (hr : 0 < Q.r)
    (hq : path m Q.start stop q) {c : Layer} (hc : band Q.d Q.b.1 (6*Q.r) c) :
    q.On none c :=
  ⟨hc.1,by rw [hq.2.1,hq.2.2]; exact (ho.central hr hc).2⟩

lemma miss_away (ho : Q.Original o m v D₀ C₁ δ (w/40) p)
    (hr : 0 < Q.r) (hs : 1000*R.r ≤ Q.r)
    (hq : path m Q.start stop q) (hq' : path m Q.start stop q')
    {a : ℝ} (ha : o.1-4*Q.r ≤ a) (hb : a+Q.r/16 ≤ o.1+4*Q.r)
    (hm : ¬ ∃ c, q.MeetsAt q' none c ∧ age Q.d c ∈ Ioo a (a+Q.r/16)) :
    ∃ side, Q.evidence R w q q' side := by
  obtain ⟨z,hz,hside⟩ := interval_away hr hs ho.1 ha hb R.b.1
  have hs' : ∃ side, ∀ t ∈ Icc z (z+Q.r/100), R.away side t := by
    rcases hside with h|h
    · exact ⟨true,fun _ ht => ht.2.trans_lt h⟩
    · exact ⟨false,fun _ ht => h.trans_le ht.1⟩
  obtain ⟨side,hout⟩ := hs'
  have hz' : z ≤ z+Q.r/100 := by linarith
  refine ⟨side,.inl ⟨z,(hz (left_mem_Icc.mpr hz')).2.1,(hz (right_mem_Icc.mpr hz')).2.2,?_⟩⟩
  intro c hc h
  have hh := hz (Ioo_subset_Icc_self h)
  have hc' : band Q.d Q.b.1 (6*Q.r) c :=
    ⟨hc,abs_le.mpr (by constructor <;> linarith [hh.2.1,hh.2.2])⟩
  exact ⟨hout _ (Ioo_subset_Icc_self h),fun he => hm ⟨c,
    ⟨ho.on_central hr hq hc',ho.on_central hr hq' hc',he⟩,hh.1⟩⟩

lemma gap_away (ho : Q.Original o m v D₀ C₁ δ (w/40) p)
    (hs : 0 < R.r) (hr : 1000*R.r ≤ Q.r) (hδ : 8*R.r ≤ δ*Q.r)
    (ht : |o.1-R.b.1| ≤ R.r/8)
    (hq : Q.d.near m J Q.B q)
    (hq' : Q.d.near m J Q.B q')
    (hc : confined Q.d q o.1 (8*Q.r) o.2 (D₀*Q.W))
    (hc' : confined Q.d q' o.1 (8*Q.r) o.2 (D₀*Q.W))
    {c : Layer} (hcut : band Q.d o.1 0 c) (hw : w/10 * Q.W < |(q.site c:ℝ)-q'.site c|) :
    ∃ side, Q.evidence R w q q' side := by
  obtain ⟨b,hb,he,hg⟩ := diameter_away ho hs hr hδ hq hq' hc hc' hcut hw
  obtain ⟨_,h₁,h₂⟩ := nested_time hs hr ho.1 ht
  refine ⟨true,.inr ⟨b,⟨hb,?_⟩,?_,hg⟩⟩
  · exact abs_le.mpr (by constructor <;> linarith [h₁.1,h₁.2])
  · rw [he];exact h₂

end TetrominoDeposition.Sh.Upright.Refill.Box
