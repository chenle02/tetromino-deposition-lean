/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.KeepRange
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofKeepSide
public import TetrominoDeposition.Sh.UprightRefillProofNestedTime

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

variable {Q R : Box} {m n : Counts} {p : Bool → History} {q : History}
  {v D₀ C₁ C₆ C₇ δ ε γ L : ℝ} {o : Cut} {J : Bool}

lemma Original.central (h : Q.Original o m v D₀ C₁ δ ε p)
    (hr : 0 < Q.r) {x : Layer} (hx : band Q.d Q.b.1 (6*Q.r) x) :
    band Q.d o.1 (8*Q.r) x ∧ x ∈ Icc Q.start stop := by
  have h₁ := abs_le.mp hx.2
  have h₂ := abs_le.mp h.1
  refine ⟨⟨hx.1,abs_le.mpr (by constructor <;> linarith)⟩,?_⟩
  unfold age at h₁
  constructor
  · refine (lt_time ?_).le
    change -(Q.d.H:ℝ) < _
    linarith [h.2.2.1]
  · refine (lt_time ?_).le
    change _ < -(↑(0:Time):ℝ)
    rw [NNReal.coe_zero]
    linarith [h.2.2.2.1]

lemma Keep.range (hk : R.Keep m n C₆ C₇ p) (hd : R.d = Q.d)
    (ho : Q.Original o m v D₀ C₁ δ ε p) (hw : WitnessPair Q.d m o L p)
    (hr : 0 < Q.r) (hW : 0 < Q.W)
    (h₀ : D₀+4 ≤ Q.D) (h₁ : C₁+4 ≤ Q.D) (hD : 30 ≤ Q.D)
    (hy : |(o.2:ℝ)-R.b.2| ≤ Q.W) (h₆ : C₆*R.B ≤ γ*Q.B) (h₇ : C₇*R.W ≤ Q.W)
    (hq : Q.d.near m J (γ*Q.B) q)
    (hc : confined Q.d q o.1 (8*Q.r) o.2 (D₀*Q.W)) (leftSide : Bool) :
    ∃ f, Q.d.near n J (2*γ*Q.B) f ∧
      confined Q.d f Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W) ∧
      ∀ x, band Q.d Q.b.1 (6*Q.r) x →
        (if leftSide then age Q.d x < R.b.1 - 6*R.r else R.b.1 + 6*R.r < age Q.d x) →
          f.site x = q.site x := by
  have hp : path m R.start stop (p J) := by
    unfold start stop
    rw [hd]
    cases J
    · exact hw.2.1.1.1
    · exact hw.1.1.1
  have hq' : R.d.near m J (γ*Q.B) q := by rw [hd]; exact hq
  obtain ⟨f,hf,he⟩ := hk.side hp hq' leftSide
  unfold start at he
  rw [hd] at hf he
  obtain ⟨hf,x,t,hx,hl,hu⟩ := hf
  refine ⟨f,⟨hf,x,t,hx,hl,by linarith⟩,?_,
    fun a ha => (he a ha.1 (ho.central hr ha).2).1⟩
  intro a ha
  obtain ⟨ht,hi⟩ := ho.central hr ha
  have ho' := ho.2.1
  have hm := abs_sub_le (f.site a:ℝ) o.2 (Q.b.2:ℝ)
  rcases (he a ha.1 hi).2 with heq|heq|hlocal
  · rw [heq] at hm ⊢
    linarith [hc _ ht,mul_le_mul_of_nonneg_right h₀ hW.le]
  · rw [heq] at hm ⊢
    have ht' : band Q.d o.1 (55*Q.r) a := ⟨ht.1,ht.2.trans (by linarith)⟩
    linarith [(ho.2.2.2.2.1 J).1 a ht',mul_le_mul_of_nonneg_right h₁ hW.le]
  · rw [abs_sub_comm] at hy
    linarith [abs_sub_le (f.site a:ℝ) R.b.2 (o.2:ℝ),mul_le_mul_of_nonneg_right hD hW.le]

end TetrominoDeposition.Sh.Upright.Refill.Box
