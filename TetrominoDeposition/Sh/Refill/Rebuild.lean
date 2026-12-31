/- Le Chen. R3. Replacing the middle. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Reference
public import TetrominoDeposition.Sh.Refill.Keep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {m n : Counts} {v C₁ C₂ C₃ : ℝ} {p : Bool → History}

lemma mark_link (hf : Q.Framed) (hW : 0 < Q.W) (hD : 30 ≤ Q.D)
    (hc : 0 ≤ C₃) (hpass : Q.Pass n v C₃ p) (J : Bool) :
    Q.link n v (2*C₃) Q.left ((p J).site Q.left) Q.right ((p J).site Q.right) := by
  let a := Shells.before (Q.b.1 - Q.d.T)
  have h : Q.point 1 a Q.b.2 := by
    have he : age Q.d a = Q.b.1 := sub_add_cancel _ _
    refine ⟨pre_layer _ _,?_⟩
    rw [he]
    unfold inside
    simp only [sub_self,abs_zero]
    constructor
    · linarith [hf.positive]
    · nlinarith
  obtain ⟨⟨q,hq,hq₁,hq₂,hq₃,hq₄⟩,⟨u,hu,hu₁,hu₂,hu₃,hu₄⟩⟩ := hpass.1 J a _ h
  obtain ⟨hw,he,hl,hr⟩ := glue hq hu (hq₂.trans hu₁.symm)
  refine ⟨_,hw,hq₁,he.trans hu₂,?_,?_⟩
  · have hadd : cost v (q.join u) = cost v q + cost v u := by
      unfold cost History.duration
      rw [pay_join,hw.2.1,hw.2.2,hq.2.1,hq.2.2,hu.2.1,hu.2.2]
      ring
    linarith
  · intro c hco
    have hi : c ∈ Icc Q.left Q.right := by
      have hx := hco.2
      rwa [hw.2.1,hw.2.2] at hx
    have hb : C₃ * Q.W ≤ 2*C₃ * Q.W := by nlinarith
    rcases le_total c a with hca|hac
    · rw [hl _ hca]
      exact le_trans (hq₄ c (on_path hq hco.1 ⟨hi.1,hca⟩)) hb
    · rw [hr _ hac]
      exact le_trans (hu₄ c (on_path hu hco.1 ⟨hac,hi.2⟩)) hb

def slack (C₁ C₂ C₃ : ℝ) := increase C₁ C₂ C₃ + 1 + C₁ + 2*C₃

lemma rebuild (hm : good m) (hn : good n) (hf : Q.Framed) (ho : Q.Outside m n)
    (hB : 0 < Q.B) (hW : 0 < Q.W) (hD : 30 ≤ Q.D)
    (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (h₃ : C₂ ≤ C₃)
    (hw : ∀ J, ∃ i, Q.Reference m n (listOf Q.d J) v C₁ C₂ (p J) i)
    (hpass : Q.Pass n v C₃ p) (J : Bool) :
    ∃ f, Q.d.nearWinner n (listOf Q.d J) (slack C₁ C₂ C₃*Q.B) f ∧
      Q.front f Q.left = Q.front (p J) Q.left ∧ back f Q.right = back (p J) Q.right ∧
      (f.restrict Q.left Q.right).Confined none {i | |(i:ℝ)-Q.b.2| ≤ 2*C₃*Q.W} := by
  have hc : 0 ≤ increase C₁ C₂ C₃ * Q.B := mul_nonneg (by unfold increase; linarith) hB.le
  obtain ⟨i,hi⟩ := hw J
  have hmax := hi.max_bound hm hn hf ho hc
    (fun a b q h ha hb => hpass.2 a b q h (.inl ⟨ha,hb⟩))
  refine reconstruct (v := v) hn hi.left_new hi.right_new hi.begin_eq ?_ ?_
  · rw [hi.end_eq]
    exact mark_link hf hW hD (by linarith : 0 ≤ C₃) hpass J
  · have he := hi.upper
    unfold sides centreCost at he ⊢
    unfold slack
    linarith

lemma same_edges {u w : History}
    (hu : path m Q.start stop u) (hw : path n Q.start stop w)
    (hl : Q.front w Q.left = Q.front u Q.left) (hr : back w Q.right = back u Q.right) :
    (∀ c ∈ Icc Q.start Q.left, w.site c = u.site c) ∧
    (∀ c ∈ Icc Q.right stop, w.site c = u.site c) := by
  constructor
  · intro c hc
    rw [← site_piece hw.1.2.2.2.1 hc,← site_piece hu.1.2.2.2.1 hc]
    exact congrArg (fun p : History => p.site c) hl
  · intro c hc
    rw [← site_piece hw.1.2.2.2.1 hc,← site_piece hu.1.2.2.2.1 hc]
    exact congrArg (fun p : History => p.site c) hr

end TetrominoDeposition.Sh.Refill.Box
