/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.FailurePair
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFailureSide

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
  {v D₀ C₁ δ γ w ξ : ℝ} {o : Cut} {J : Bool} {S : Scales}

lemma more {d : Data} {L H : ℝ} (h : d.near m J L q) (hle : L ≤ H) :
    d.near m J H q := by
  obtain ⟨hp,x,t,hx,h₀,h₁⟩ := h
  exact ⟨hp,x,t,hx,h₀,h₁.trans hle⟩

lemma failed_pair (ho : Q.Original o m v D₀ C₁ δ (w/40) p)
    (hs : 0 < R.r) (hr : 1000*R.r ≤ Q.r) (hδ : 8*R.r ≤ δ*Q.r)
    (ht : |o.1-R.b.1| ≤ R.r/8) (hγ : γ ≤ 1) (hb : Q.B = S.B Q.r)
    (hB : 0 < Q.B) (hw : Q.W = S.W Q.r)
    (h : ¬ Tests S Q.d m o Q.r D₀ γ γ w) :
    ∃ J q q' side,
      Q.d.near m J (γ*Q.B) q ∧
      Q.d.near m J (γ*Q.B) q' ∧
      confined Q.d q o.1 (8*Q.r) o.2 (D₀*Q.W) ∧
      confined Q.d q' o.1 (8*Q.r) o.2 (D₀*Q.W) ∧ Q.evidence R w q q' side := by
  by_contra hno
  apply h
  intro J
  dsimp only
  rw [← hb,← hw]
  constructor
  · intro q q' hq hq' a ha ha'
    by_contra hm
    obtain ⟨s,hh⟩ := miss_away (R := R) ho (by linarith) hr hq.1.1 hq'.1.1 ha ha' hm
    exact hno ⟨J,q,q',s,hq.1,hq'.1,hq.2,hq'.2,hh⟩
  · intro q q' hq hq' c hc
    refine le_of_not_gt fun hm => ?_
    have he := mul_le_of_le_one_left hB.le hγ
    obtain ⟨s,hh⟩ := gap_away ho hs hr hδ ht (more hq.1 he) (more hq'.1 he) hq.2 hq'.2 hc hm
    exact hno ⟨J,q,q',s,hq.1,hq'.1,hq.2,hq'.2,hh⟩

lemma evidence.preserve {side : Bool} {f f' : History}
    (h : Q.evidence R w q q' side) (hr : 0 < Q.r)
    (he : ∀ c, band Q.d Q.b.1 (6*Q.r) c → R.away side (age Q.d c) → f.site c = q.site c)
    (he' : ∀ c, band Q.d Q.b.1 (6*Q.r) c → R.away side (age Q.d c) → f'.site c = q'.site c) :
    Q.evidence R w f f' side := by
  rcases h with ⟨z,hz,hz',h⟩ | ⟨c,hc,ht,h⟩
  · refine .inl ⟨z,hz,hz',fun c hc ha => ?_⟩
    obtain ⟨ht,hne⟩ := h c hc ha
    have hb : band Q.d Q.b.1 (6*Q.r) c :=
      ⟨hc,abs_le.mpr (by constructor <;> linarith [ha.1,ha.2])⟩
    exact ⟨ht,by rwa [he c hb ht,he' c hb ht]⟩
  · have hb : band Q.d Q.b.1 (6*Q.r) c := ⟨hc.1,hc.2.trans (by linarith)⟩
    exact .inr ⟨c,hc,ht,by rwa [he c hb ht,he' c hb ht]⟩

end TetrominoDeposition.Sh.Upright.Refill.Box
