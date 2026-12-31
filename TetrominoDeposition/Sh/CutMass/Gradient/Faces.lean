/- Le Chen. B2–B4. Rounding and comparison on both faces of every cut, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Gradient.Height
public import TetrominoDeposition.Sh.CutMass.Gradient.Trials
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Gradient

variable {n : Counts} {T : Time} {w : ℕ} {a : Layer} {x y : ℤ} {R Q δ H : ℝ}

lemma round_age (ha : Span (pre T) a) (ha' : Span a (post 0)) :
    ∃ i ∈ Finset.range (⌊(T:ℝ)⌋₊ + 1),
      pre (T-(i:Time)) ≤ a ∧ time a < -((T-(i:Time) : Time) : ℝ)+1 := by
  let t := (T:ℝ) + time a
  have h₀ : -(T:ℝ) ≤ time a := Prod.Lex.monotone_fst _ _ ha.2.2.1
  have h₁ : time a ≤ -(↑(0:Time) : ℝ) := Prod.Lex.monotone_fst _ _ ha'.2.2.1
  simp only [NNReal.coe_zero,neg_zero] at h₁
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ T := by unfold t; linarith
  have hi : (↑⌊t⌋₊ : Time) ≤ T := by exact_mod_cast (Nat.floor_le ht).trans ht'
  refine ⟨⌊t⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ht')),?_,?_⟩
  · have h : -((T-(⌊t⌋₊:Time) : Time) : ℝ) ≤ time a := by
      rw [NNReal.coe_sub hi,NNReal.coe_natCast]
      linarith [show (↑⌊t⌋₊:ℝ) ≤ (T:ℝ) + time a from Nat.floor_le ht]
    rcases h.eq_or_lt with h | h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.zero_le _⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · rw [NNReal.coe_sub hi,NNReal.coe_natCast]
    linarith [show (T:ℝ) + time a < ↑⌊t⌋₊ + 1 from Nat.lt_floor_add_one t]

def Moves (n : Counts) (T : Time) (w : ℕ) (H R : ℝ) : Prop :=
  ∀ c : Time, c ≤ T → (w:Time) ≤ c → ∀ p, path n (pre c) (post 0) p →
    |(p.start:ℝ)| ≤ H →
    (∀ q, path n (pre c) (post 0) q → q.start = p.start → pay q ≤ pay p) →
    |(p.site (pre (c - (w:Time))) : ℝ) - p.start| ≤ R

lemma along (hn : good n) (ha : Span (pre T) a) (ha' : Span a (post 0))
    (hw : 1 ≤ w) (hδ : 0 < δ) (hR : R ≤ δ*w) (hQ : H + δ*T ≤ Q)
    (hm : Moves n T w H R) (hb : ∀ j ∈ grid T Q, ¬bad n T w R j)
    (hx : |(x:ℝ)| ≤ H) (hy : |(y:ℝ)| ≤ H) (hxy : |(y:ℝ)-x| ≤ 3) :
    value n a y ≤ ((200*w:ℕ):ℝ) + value n a x := by
  obtain ⟨i,hi,hc,hc'⟩ := round_age ha ha'
  let c := T - (i:Time)
  let s := c - (w:Time)
  have hT : c ≤ T := tsub_le_self
  have hsc : s ≤ c := tsub_le_self
  have hH : H ≤ Q := (le_add_of_nonneg_right (by positivity : 0 ≤ δ*(T:ℝ))).trans hQ
  have hd : ¬chain n s (200*w+1) y (Ioc s c) := fun h =>
    hb (i,y,x) (Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr
      ⟨in_sites (hy.trans hH),in_sites (hx.trans hH)⟩⟩) (Or.inl h)
  by_cases h : (w:Time) ≤ c
  · have hs : a ≤ pre (s + ((w-1:ℕ):Time)) := by
      apply Prod.Lex.le_iff.mpr
      left
      change time a < -(↑(s + ((w-1:ℕ):Time)) : ℝ)
      change time a < -(c:ℝ)+1 at hc'
      unfold s
      rw [NNReal.coe_add,NNReal.coe_sub h,NNReal.coe_natCast,NNReal.coe_natCast,
        Nat.cast_sub hw,Nat.cast_one]
      linarith
    refine Gradient.compare (R := R) hn ha' hc hs hsc hd ?_ ?_
    · intro p hp he hmax
      rw [← he]
      exact hm c hT h p hp (he.symm ▸ hy) (fun q hq hq' => hmax q hq (hq'.trans he))
    · intro z hz
      have hwT : (w:ℝ) ≤ T := by exact_mod_cast h.trans hT
      have hz' : |(z:ℝ)| ≤ Q := calc
        _ ≤ |(z:ℝ)-y| + |(y:ℝ)| := by simpa using abs_sub_le (z:ℝ) y 0
        _ ≤ δ*T + H := add_le_add (hz.trans (hR.trans (by gcongr))) hy
        _ ≤ _ := by linarith
      have hzx := (abs_sub_le (z:ℝ) y x).trans (add_le_add hz hxy)
      exact le_of_not_gt fun hm' => hb (i,x,z) (Finset.mem_product.mpr ⟨hi,
        Finset.mem_product.mpr ⟨in_sites (hx.trans hH),in_sites hz'⟩⟩) (Or.inr ⟨hzx,hm'⟩)
  · have hs : s = 0 := tsub_eq_zero_of_le (le_of_not_ge h)
    rw [hs] at hd
    exact (low hn ha' hc hd).trans (le_add_of_nonneg_right (nonneg hn ha' _))

end Gradient

end TetrominoDeposition.Sh.Cuts.Parts
