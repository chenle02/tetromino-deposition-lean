/-
Le Chen. The first crossing and the displacement cost of the completed piece. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GuardPenaltyStep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e p u l ξ B b z M : ℝ} {x y : ℤ} {G : Finset ℝ} {F : Finset ℤ}

lemma not_crossAt_bounds (hc : ω ∉ X.crossAt e u l ξ B F p) (hy : y ∈ F) :
    X.score (e-p) p (u+l) y ω - p*(X.speed u+l*ξ) ≤ 5*B ∧
    X.score (e-p) p (u-l) y ω - p*(X.speed u-l*ξ) ≤ 5*B :=
  ⟨le_of_not_gt fun h => hc (.inl ⟨y,hy,h⟩),le_of_not_gt fun h => hc (.inr ⟨y,hy,h⟩)⟩

lemma HasScore.cross_penalty (h : X.HasScore (e-p) p u x y ω b)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hplus : X.score (e-p) p (u+l) y ω - p*(X.speed u+l*ξ) ≤ M)
    (hminus : X.score (e-p) p (u-l) y ω - p*(X.speed u-l*ξ) ≤ M) :
    b - p*X.speed u + l*|(x : ℝ)-y-ξ*p| ≤ M :=
  (h.penalty hn hd l (X.speed u) ξ).trans
    (max_le (by linarith only [hplus]) (by linarith only [hminus]))

/-- A path with large excess forces some crossing no later than its duration.
The site that triggered the first crossing may be different from y. -/
lemma first_cross_of_excess (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hB : 0 < B) (hz : 6 < z) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (hp : p ∈ G) (hy : y ∈ F) (hb : X.HasScore (e-p) p u x y ω b)
    (h : z*B < b - p*X.speed u + l/2 * |(x : ℝ)-y-ξ*p|) :
    ∃ t : G, ω ∈ firstOn (fun s : G => X.crossAt e u l ξ B F s) t ∧
      0 < (t : ℝ) ∧ (t : ℝ) ≤ p := by
  have hc : ω ∈ X.crossAt e u l ξ B F p := by
    by_contra hno
    obtain ⟨h₁,h₂⟩ := not_crossAt_bounds hno hy
    have h₃ := hb.cross_penalty hn hd h₁ h₂
    have hzB := mul_lt_mul_of_pos_right hz hB
    have hpos := mul_nonneg hl.le (abs_nonneg ((x : ℝ)-y-ξ*p))
    linarith only [h,h₃,hzB,hB,hpos]
  let A := fun s : G => X.crossAt e u l ξ B F s
  have hu : ω ∈ ⋃ s, firstOn A s := by
    rw [firstOn_cover]
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hu
  exact ⟨t,ht,crossAt_pos hn hd hB (hG t t.property).1 ht.1,
    le_of_not_gt fun hlt => ht.2 ⟨p,hp⟩ hlt hc⟩

lemma first_cross_penalty (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (h₀ : 0 ∈ G) {t : G}
    (ht : ω ∈ firstOn (fun s : G => X.crossAt e u l ξ B F s) t) (hpos : 0 < (t : ℝ))
    (hy : y ∈ F) (hg : X.guarded e u l ξ B G y ω)
    (hb : X.HasScore (e-t) t u x y ω b) :
    b - t*X.speed u + l*|(x : ℝ)-y-ξ*t| ≤ 6*B := by
  obtain ⟨s,hst,hstep⟩ := gridStep_prev h₀ t.property hpos
  have hno : ω ∉ X.crossAt e u l ξ B F s := ht.2 ⟨s,hstep.left⟩ hst
  obtain ⟨h₁,h₂⟩ := not_crossAt_bounds hno hy
  exact hb.cross_penalty hn hd (hg.1.step hn hd hG hstep h₁) (hg.2.step hn hd hG hstep h₂)

end TetrominoDeposition.Ages.Diagram
