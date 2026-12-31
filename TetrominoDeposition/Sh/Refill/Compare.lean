/- Le Chen. R3. Replacing the middle. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Rebuild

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

variable {Q : Box} {o : Cut} {m n : Counts} {v D₀ C₁ C₂ C₃ L δ ε C : ℝ}
  {p f : Bool → History} {a b : Layer} {x y : ℤ}

lemma apart (hf : Q.Framed) (hw : Witness Q.d m o L p) (ho : Q.Original o m v D₀ C₁ δ ε p)
    (hp : ∀ J, path m Q.start stop (p J)) :
    (Q.front (p true) Q.left).Apart (Q.front (p false) Q.left) none := by
  have hr := hf.positive
  have ht : 0 < o.1 := by linarith [ho.2.2.1]
  have hu : o.1 ≤ (Q.d.T : ℝ) := by linarith [ho.2.2.2.1]
  let c := Vacancy.face Q.d.T o.1.toNNReal
  have he : time c = o.1-Q.d.T := by
    unfold c Vacancy.face
    rw [ite_eq_right (Real.toNNReal_pos.mpr ht).ne']
    change -(↑(Q.d.T - o.1.toNNReal) : ℝ) = _
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hu),Real.coe_toNNReal _ ht.le]
    ring
  have hlt : Q.left ≤ c := by
    refine le_of_lt (lt_time ?_)
    rw [he]
    change Q.b.1 - 15*Q.r - Q.d.T < _
    linarith [(abs_le.mp ho.1).1]
  intro t h
  have h₁ : t ∈ Icc Q.start Q.left := h.1.2
  have h₂ : t ∈ Icc Q.start c := ⟨h₁.1,h₁.2.trans hlt⟩
  refine hw.2.2 t ⟨⟨h.1.1,h₂⟩,⟨h.1.1,h₂⟩,?_⟩
  erw [site_piece (hp true).1.2.2.2.1 h₂,site_piece (hp false).1.2.2.2.1 h₂,
    ← site_piece (hp true).1.2.2.2.1 h₁,← site_piece (hp false).1.2.2.2.1 h₁]
  exact h.2.2

lemma rescale_link {W H : ℝ} (hl : Q.link n v C₃ a x b y)
    (hw : C₃*Q.W ≤ W) (hh : C₃*Q.B ≤ H) :
    ∃ q, path n a b q ∧ q.start = x ∧ q.finish = y ∧ cost v q ≤ H ∧
      q.Confined none {i | |(i:ℝ)-Q.b.2| ≤ W} := by
  obtain ⟨q,hq,ha,hb,hc,hd⟩ := hl
  exact ⟨q,hq,ha,hb,hc.trans hh,fun i hi => le_trans (hd i hi) hw⟩

lemma confine {W : ℝ} {u w : History} (hf : Q.Framed)
    (ho : Q.Original o m v D₀ C₁ δ ε p) (J : Bool) (he : u = p J)
    (hu : path m Q.start stop u) (hw : path n Q.start stop w)
    (hl : Q.front w Q.left = Q.front u Q.left) (hr : back w Q.right = back u Q.right)
    (hmid : (w.restrict Q.left Q.right).Confined none {i | |(i:ℝ)-Q.b.2| ≤ W})
    (hW : (C₁+1)*Q.W ≤ W) :
    confined Q.d w (Q.b.1-3*Q.r) (8*(6*Q.r)) Q.b.2 W := by
  subst u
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
      change -(Q.d.T:ℝ) < _
      linarith [ho.2.2.1]
    · apply le_of_lt;apply lt_time
      change _ < -(↑(0:Time):ℝ)
      rw [NNReal.coe_zero]
      linarith [ho.2.2.2.1]
  have hbound : |((p J).site t : ℝ) - Q.b.2| ≤ W := by
    have hs := (ho.2.2.2.2.1 J).1 t hband
    linarith [abs_sub_le ((p J).site t : ℝ) o.2 (Q.b.2:ℝ),ho.2.1]
  obtain ⟨hleft,hright⟩ := same_edges hu hw hl hr
  rcases le_total t Q.left with h|h
  · rwa [hleft _ ⟨ho₁.1,h⟩]
  rcases le_total Q.right t with h'|h'
  · rwa [hright _ ⟨h',ho₁.2⟩]
  rw [← site_piece hw.1.2.2.2.1 (show t ∈ Icc Q.left Q.right from ⟨h,h'⟩)]
  exact hmid t ⟨ht.1,h,h'⟩

end TetrominoDeposition.Sh.Refill.Box
