/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.ShellLinks
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRounded

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

def Short (Q : Box) (n : Counts) (v C : ℝ) : Prop :=
  ∀ a b x y, band Q.d Q.b.1 (22*Q.r) a → band Q.d Q.b.1 (22*Q.r) b →
    |((x:ℤ):ℝ)-Q.b.2| ≤ Q.D*Q.W+1 → |((y:ℤ):ℝ)-Q.b.2| ≤ Q.D*Q.W+1 →
    (3*Q.r ≤ time b-time a → Q.link n v C a x b y) ∧
    ∀ p, path n a b p → p.start = x → p.finish = y → -(C*Q.B) ≤ cost v p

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
  · change |Q.b.1-15*Q.r-Q.d.H+Q.d.H-Q.b.1| ≤ _
    rw [abs_le];constructor <;> linarith
  · change |Q.b.1+9*Q.r-Q.d.H+Q.d.H-Q.b.1| ≤ _
    rw [abs_le];constructor <;> linarith

/-- Short controls all links of every eligible witness, before and after
the refill. Its lower bound allows the competitor to leave the cylinder. -/
lemma pass_of_short (ho : Q.Original o m v D₀ Z δ η p) (hr : 0 < Q.r)
    (hW : 1 ≤ Q.W) (hD : Z+4 ≤ Q.D) (h : Short Q n v C) :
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

end TetrominoDeposition.Sh.Upright.Refill
