/-
Le Chen. A piece of bounded cost is also a path of the changed clocks, as its range is
bounded and the clocks agree there. And the crossing of the filling at a window site. Book,
Chapter 16: "All these paths have bounded range depending on Z, so with D fixed large enough
they use the indicated clocks".
-/
module

public import TetrominoDeposition.Exchange.MatchSite

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X Y : AxisZ} {n m : History} {v r W B K A Lb δ η : ℝ}

/-- A piece n of X from the layer a to the layer d, of cost at most A B, is a piece of Y if the
launches of X and Y agree between a and d at the sites up to Lb W. -/
theorem carry {a d : Layer} {x y : ℤ} (hn : Endpoints X none a d x y n)
    (hT : BoundedPaths X none v r W B 8 K A Lb δ η) (ha : nearTime (8*r) a)
    (hd : nearTime (8*r) d) (hx : |(x:ℝ)| ≤ K*W) (hA : n.cost v ≤ A*B)
    (h : ∀ t, a ≤ before t → after t ≤ d → ∀ (j : ℤ) e, |(j:ℝ)| ≤ Lb*W →
      (Launch X t (j,e) ↔ Launch Y t (j,e))) : Endpoints Y none a d x y n := by
  refine persist_ends hn fun t h1 h2 e => h t h1 h2 _ e ?_
  have h3 := ((hT n hn.1.1 (by rw [hn.1.2.1]; exact ha) (by rw [hn.1.2.2]; exact hd)
    (.inl (by rw [hn.2.1]; exact hx))).2.2 hA).1
  refine h3 (before t) ⟨before_layer _ _,by rw [hn.1.2.1]; exact h1,by
    rw [hn.1.2.2]; exact (before_after t).le.trans h2⟩ (abs_le.mpr ⟨?_,?_⟩)
  · exact (abs_le.mp ha).1.trans (Prod.Lex.monotone_fst _ _ h1)
  · exact (Prod.Lex.monotone_fst _ _ h2).trans (abs_le.mp hd).2

/-- The crossing of the filling at the site b, followed by a piece m of the changed clocks. -/
theorem cross {b : ℤ} {h' : ℝ} {d : Layer} {y : ℤ} (hc : Cutting Y)
    (hR : Returns Y none v r W B K h' η) (hb : |(b:ℝ)| ≤ K*W)
    (hm : Endpoints Y none (before (h'*r)) d b y m) :
    ∃ n₁, Endpoints Y none (before (-(h'*r))) d b y n₁ ∧ n₁.cost v ≤ η*B + m.cost v := by
  obtain ⟨p,hp,cp,-⟩ := hR b hb (before (-(h'*r))) (before (h'*r)) (before_layer _ _)
    (before_layer _ _) rfl rfl
  obtain ⟨g,cg⟩ := glue hc hp hm v
  exact ⟨_,g,by rw [cg]; linarith [le_abs_self (p.cost v)]⟩

end TetrominoDeposition.Exchange.Match
