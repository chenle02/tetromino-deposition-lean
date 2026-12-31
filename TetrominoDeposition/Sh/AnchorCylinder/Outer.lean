/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorInteriorTarget
public import TetrominoDeposition.Sh.Anchor.Lists

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

/-- Prices from the two exterior portions. A missing endpoint pair has
no price. Only the times in the original cylinder are confined. -/
def outside (Q : Box) (n : Counts) (J : Bool) (a b : Layer) (x y : ℤ) : Set ℝ :=
  {v | ∃ l r s, path n (pre Q.d.T) a l ∧ path n b (post 0) r ∧
    fromList (listOf Q.d J) l s ∧ l.finish = x ∧ r.start = y ∧ v = s + pay r ∧
    (∀ c, band Q.d Q.b.1 (6*Q.r) c → c ≤ a → |(l.site c:ℝ)-Q.b.2| ≤ Q.D*Q.W) ∧
    (∀ c, band Q.d Q.b.1 (6*Q.r) c → b ≤ c → |(r.site c:ℝ)-Q.b.2| ≤ Q.D*Q.W)}

lemma outside_finite (hn : good n) :
    (outside Q n J a b x y).Finite := by
  have ht := totals_finite hn (listOf Q.d J) (pre Q.d.T) a
  have hr := paths_finite hn b (post 0) y
  apply ((ht.prod hr).image (fun z => z.1 + pay z.2)).subset
  rintro _ ⟨l,r,s,hl,hp,hf,_,hy,rfl,_⟩
  exact ⟨(s,r),⟨⟨l,hl,hf⟩,hp,hy⟩,rfl⟩

lemma attain (hn : good n) (hv : v ∈ outside Q n J a b x y) :
    ∃ z, IsGreatest (outside Q n J a b x y) z ∧ v ≤ z := by
  obtain ⟨z,hz,hm⟩ := Set.exists_max_image _ id (outside_finite hn) ⟨v,hv⟩
  exact ⟨z,⟨hz,fun _ ht => hm _ ht⟩,hm v hv⟩

def room (Q : Box) (p : History) :=
  ∀ c, p.On none c → |(p.site c:ℝ)-Q.b.2| ≤ Q.D*Q.W

lemma extend (hv : v ∈ outside Q n J a b x y) (hp : path n a b p)
    (hx : p.start = x) (hy : p.finish = y) (hr : room Q p) :
    ∃ u, Scored Q n J u (v + pay p) := by
  obtain ⟨l,r,s,hl,ht,⟨i,hi,hs⟩,he,hf,rfl,hlc,hrc⟩ := hv
  obtain ⟨hlp,hf',hleft,hmid⟩ := glue hl hp (he.trans hx.symm)
  obtain ⟨hu,_,hlm,hright⟩ := glue hlp ht (hf'.trans (hy.trans hf.symm))
  refine ⟨_,hu,⟨i,hi,?_⟩,?_⟩
  · rw [pay_join,pay_join,hs]
    ring
  intro c hc
  rcases le_total b c with hb|hb
  · rw [hright c hb]
    exact hrc _ hc hb
  rw [hlm c hb]
  rcases le_total c a with ha|ha
  · rw [hleft c ha]
    exact hlc _ hc ha
  rw [hmid c ha]
  exact hr c (on_path hp hc.1 ⟨ha,hb⟩)

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
