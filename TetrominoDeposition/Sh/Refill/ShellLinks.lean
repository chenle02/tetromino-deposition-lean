/- Le Chen. R2. Regular radii. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Sh.Refill.Rounded

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Q : Refill.Box} {m n : Counts} {v D₀ C Z δ η : ℝ}
  {o : Cut} {p : Bool → History}

lemma Box.points (hr : 0 < Q.r) {c : Layer} {x : ℤ} (h : Q.point 1 c x) :
    band Q.d Q.b.1 (22*Q.r) c := ⟨h.1,h.2.1.trans (by linarith)⟩

lemma Box.ends (ho : Q.Original o m v D₀ Z δ η p) (hr : 0 < Q.r) (hW : 1 ≤ Q.W)
    (hD : Z+4 ≤ Q.D) (j : Bool) :
    band Q.d Q.b.1 (22*Q.r) Q.left ∧ band Q.d Q.b.1 (22*Q.r) Q.right ∧
    |((p j).site Q.left:ℝ)-Q.b.2| ≤ Q.D*Q.W+1 ∧
    |((p j).site Q.right:ℝ)-Q.b.2| ≤ Q.D*Q.W+1 := by
  have hw := Box.marks ho hr j
  have h : (Z+1)*Q.W ≤ Q.D*Q.W+1 := by nlinarith
  refine ⟨⟨.inl rfl,?_⟩,⟨.inr (.inl rfl),?_⟩,hw.1.trans h,hw.2.trans h⟩
  · change |Q.b.1-15*Q.r-Q.d.T+Q.d.T-Q.b.1| ≤ _
    rw [abs_le];constructor <;> linarith
  · change |Q.b.1+9*Q.r-Q.d.T+Q.d.T-Q.b.1| ≤ _
    rw [abs_le];constructor <;> linarith

/-- Short controls all links of every eligible witness, before and after
the refill. Its lower bound allows the competitor to leave the cylinder. -/
lemma pass_of_short (ho : Q.Original o m v D₀ Z δ η p) (hr : 0 < Q.r)
    (hW : 1 ≤ Q.W) (hD : Z+4 ≤ Q.D) (h : AnchorShell.Short Q n v C) :
    Q.Pass n v C p := by
  constructor
  · intro j c x hx
    obtain ⟨ha,hb,hi,hk⟩ := Box.ends ho hr hW hD j
    obtain ⟨ht,ht'⟩ := Box.durations hx
    have ht₀ := Box.points hr hx
    exact ⟨(h _ _ _ _ ha ht₀ hi hx.2.2).1 (by linarith [ht.1]),
      (h _ _ _ _ ht₀ hb hx.2.2 hk).1 ht'.1⟩
  · rintro a b q hq (⟨ha,hb⟩|⟨rfl,rfl,j,hi,hk⟩)
    · exact (h _ _ _ _ (Box.points hr ha) (Box.points hr hb) ha.2.2 hb.2.2).2 q hq rfl rfl
    · obtain ⟨ha,hb,hi',hk'⟩ := Box.ends ho hr hW hD j
      exact (h _ _ _ _ ha hb hi' hk').2 q hq hi hk

lemma pass_mono {C' : ℝ} (hc : C ≤ C') (hb : 0 ≤ Q.B) (hw : 0 ≤ Q.W)
    (h : Q.Pass n v C p) : Q.Pass n v C' p := by
  have h₁ := mul_le_mul_of_nonneg_right hc hb
  have h₂ := mul_le_mul_of_nonneg_right hc hw
  have lift : ∀ {a i b k}, Q.link n v C a i b k → Q.link n v C' a i b k := by
    rintro a i b k ⟨q,hq,hi,hk,hc',hh⟩
    exact ⟨q,hq,hi,hk,hc'.trans h₁,fun t ht => le_trans (hh t ht) h₂⟩
  exact ⟨fun j c x hx => (h.1 j c x hx).imp lift lift,
    fun a b q hq he => (neg_le_neg h₁).trans (h.2 a b q hq he)⟩

end TetrominoDeposition.Sh.Refill
