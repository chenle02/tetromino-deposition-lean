/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Compare (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRebuild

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

variable {Q : Box} {o : Cut} {m n : Counts} {v D₀ C₁ C₂ C₃ L δ ε C : ℝ}
  {p f : Bool → History} {a b : Layer} {x y : ℤ}

lemma retained_early (hf : Q.Framed) (hw : WitnessPair Q.d m o L p)
    (ho : Q.Original o m v D₀ C₁ δ ε p)
    (hp : ∀ J, path n Q.start stop (f J))
    (hk : ∀ J, Q.RetainedEnds (p J) (f J) (C₃*Q.W)) :
    Count.Early (time Q.left) (f false) (f true) := by
  intro c hc h
  have ht : o.1 ≤ (Q.d.H:ℝ) := by linarith [ho.2.2.2.1,hf.positive]
  let a := pre (Q.d.atCut m o).r
  have he : time a = o.1-Q.d.H := by
    change -((Real.toNNReal ((Q.d.H:ℝ) - o.1)):ℝ) = _
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
    ring
  have h₁ : c ∈ Icc Q.start stop := by
    rw [← (hp false).2.1,← (hp false).2.2]
    exact h.1.2
  have h₂ : c ∈ Icc Q.start a := by
    refine ⟨h₁.1, (lt_time ?_).le⟩
    rw [he]
    change time c ≤ Q.b.1 - 15*Q.r - Q.d.H at hc
    linarith [(abs_le.mp ho.1).1,hf.positive]
  refine hw.2.2 c ⟨⟨h.1.1,h₂⟩,⟨h.1.1,h₂⟩,?_⟩
  have hA := (witness_near hw true).1
  have hB := (witness_near hw false).1
  erw [site_piece hA.1.2.2.2.1 h₂,site_piece hB.1.2.2.2.1 h₂,
    ← (hk true).1 c h₁ (.inl hc),← (hk false).1 c h₁ (.inl hc)]
  exact h.2.2.symm

lemma rescale_link {W H : ℝ} (hl : Q.link n v C₃ a x b y)
    (hw : C₃*Q.W ≤ W) (hh : C₃*Q.B ≤ H) :
    ∃ q, path n a b q ∧ q.start = x ∧ q.finish = y ∧ cost v q ≤ H ∧
      q.Confined none {i | |(i:ℝ)-Q.b.2| ≤ W} := by
  obtain ⟨q,hq,ha,hb,hc,hd⟩ := hl
  exact ⟨q,hq,ha,hb,hc.trans hh,fun i hi => le_trans (hd i hi) hw⟩

lemma confine {W : ℝ} (hf : Q.Framed) {w : History}
    (ho : Q.Original o m v D₀ C₁ δ ε p) (J : Bool)
    (hk : Q.RetainedEnds (p J) w (C₃*Q.W))
    (hstay : C₃*Q.W ≤ W) (hW : (C₁+1)*Q.W ≤ W) :
    confined Q.d w (Q.b.1-3*Q.r) (8*(6*Q.r)) Q.b.2 W := by
  intro t ht
  have h₁ := abs_le.mp ht.2
  have h₂ := abs_le.mp ho.1
  have hr' := hf.positive
  have hband : band Q.d o.1 (55*Q.r) t := ⟨ht.1,abs_le.mpr (by constructor <;> linarith)⟩
  have ho₁ : t ∈ Icc Q.start stop := by
    have h := abs_le.mp hband.2
    unfold age at h
    constructor
    · apply le_of_lt;apply lt_time
      change -(Q.d.H:ℝ) < _
      linarith [ho.2.2.1]
    · apply le_of_lt;apply lt_time
      change _ < -(↑(0:Time):ℝ)
      rw [NNReal.coe_zero]
      linarith [ho.2.2.2.1]
  have hbound : |((p J).site t : ℝ) - Q.b.2| ≤ W := by
    have hs := (ho.2.2.2.2.1 J).1 t hband
    linarith [abs_sub_le ((p J).site t : ℝ) o.2 (Q.b.2:ℝ),ho.2.1]
  rcases hk.2 t ho₁ ht.1 with he|he
  · rwa [he]
  exact he.trans hstay

end TetrominoDeposition.Sh.Upright.Refill.Box
