/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.NestedTime
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofVisits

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

variable {r s a t u u' : ℝ}

/-- Shrink inside the open failure interval. The endpoints of the
retained interval are both strictly outside the smaller closed strip. -/
lemma interval_away (hr : 0 < r) (hs : 1000*s ≤ r) (ht : |t-u| ≤ r/8)
    (ha : t-4*r ≤ a) (hb : a+r/16 ≤ t+4*r) (u' : ℝ) :
    ∃ z, Icc z (z+r/100) ⊆ Ioo a (a+r/16) ∩ Icc (u-4.5*r) (u+4.5*r) ∧
      (z+r/100 < u'-6*s ∨ u'+6*s < z) := by
  have h := abs_le.mp ht
  by_cases hh : a + r/50 < u'-6*s
  · refine ⟨a+r/100,?_,.inl (by linarith)⟩
    rintro x ⟨hx,hy⟩
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  · refine ⟨a+r/25,?_,.inr (by linarith)⟩
    rintro x ⟨hx,hy⟩
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

lemma nested_time (hr : 0 < s) (hs : 1000*s ≤ r)
    (ht : |t-u| ≤ r/8) (ht' : |t-u'| ≤ s/8) :
    Icc (u'-6*s) (u'+6*s) ⊆ Ioo (u-6*r) (u+6*r) ∧
    t-8*s ∈ Icc (u-4.5*r) (u+4.5*r) ∧ t-8*s < u'-6*s := by
  have h := abs_le.mp ht
  have h' := abs_le.mp ht'
  refine ⟨?_,by constructor <;> linarith,by linarith⟩
  rintro x ⟨hx,hy⟩
  constructor <;> linarith

variable {Q : Box} {o : Cut} {m : Counts} {v D₀ C δ w : ℝ} {p : Bool → History}
  {q q' : History} {J : Bool} {c : Layer}

/-- Moving from either face at the cut to the layer preceding the
smaller strip loses at most w W/20 in separation. -/
lemma diameter_away (ho : Q.Original o m v D₀ C δ (w/40) p)
    (hs : 0 < s) (hr : 1000*s ≤ Q.r) (hδ : 8*s ≤ δ*Q.r)
    (hq : Q.d.near m J Q.B q)
    (hq' : Q.d.near m J Q.B q')
    (hc : confined Q.d q o.1 (8*Q.r) o.2 (D₀*Q.W))
    (hc' : confined Q.d q' o.1 (8*Q.r) o.2 (D₀*Q.W))
    (hcut : band Q.d o.1 0 c) (hw : w/10 * Q.W < |(q.site c:ℝ) - q'.site c|) :
    ∃ b, IsLayer none b ∧ age Q.d b = o.1-8*s ∧
      w/20 * Q.W < |(q.site b:ℝ) - q'.site b| := by
  let b := Shells.before (o.1-8*s-Q.d.H)
  have he : age Q.d b = o.1-8*s := sub_add_cancel _ _
  have h₁ : band Q.d o.1 (6.5*Q.r) c := ⟨hcut.1,hcut.2.trans (by linarith)⟩
  have h₂ : band Q.d o.1 (6.5*Q.r) b :=
    ⟨Or.inl rfl,by rw [he,abs_le]; constructor <;> linarith⟩
  have ht : |time c-time b| ≤ δ*Q.r := by
    have h := abs_le.mp hcut.2
    unfold age at h he
    rw [abs_le]; constructor <;> linarith
  have h := ho.2.2.2.2.2 J
  have h₃ := h q hq hc c b h₁ h₂ ht
  have h₄ := h q' hq' hc' c b h₁ h₂ ht
  rw [abs_sub_comm] at h₄
  refine ⟨b,h₂.1,he,?_⟩
  linarith [abs_sub_le (q.site c:ℝ) (q.site b) (q'.site c),
    abs_sub_le (q.site b:ℝ) (q'.site b) (q'.site c)]

end TetrominoDeposition.Sh.Upright.Refill.Box
