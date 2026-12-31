/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.EdgeSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {s t : Time} {x y a b : ℤ}
  {f g h : Profile ℝ} {w : Window} {k l : ℕ} {u v : ℝ}

def startsNear (n : Counts) (m : Marks) (w : Window) (y : ℤ) (k : ℕ) :=
  ∀ cs x q, Route n m w.val.1 y (Ioc w.val.1 w.val.2) cs x q → |x-y| ≤ k

lemma compare_ends (hn : good n) (hf : Monotone (h-f))
    (hl : startsNear n m w (-(k:ℤ)) l) (hr : startsNear n m w k l) :
    let T := fun g => flow realStep n m w.val.1 g w.val.2
    (T h - T f) k - (T h - T f) (-(k:ℤ)) ≤
      (h-f) ((k+l:ℕ):ℤ) - (h-f) (-((k+l:ℕ):ℤ)) := by
  obtain ⟨⟨xs,i,p⟩,hx,ex⟩ :=
    (profile_max (s:=w.val.1) (t:=w.val.2) (y:=-(k:ℤ)) (b:=m) hn f).1
  obtain ⟨⟨ys,j,q⟩,hy,ey⟩ :=
    (profile_max (s:=w.val.1) (t:=w.val.2) (y:=k) (b:=m) hn h).1
  have gl : h i + p ≤ flow realStep n m w.val.1 h w.val.2 (-(k:ℤ)) :=
    (profile_max hn h).2 ⟨(xs,i,p),hx,rfl⟩
  have gr : f j + q ≤ flow realStep n m w.val.1 f w.val.2 k :=
    (profile_max hn f).2 ⟨(ys,j,q),hy,rfl⟩
  have il := abs_le.mp (hl xs i p hx)
  have jr := abs_le.mp (hr ys j q hy)
  have fl := hf (show -((k+l:ℕ):ℤ) ≤ i by omega)
  have fr := hf (show j ≤ ((k+l:ℕ):ℤ) by omega)
  simp only [Pi.sub_apply,offer] at ex ey fl fr ⊢
  linarith

theorem edge_contraction (hn : good n)
    (hl : startsNear n m w (-(k:ℤ)) l) (hr : startsNear n m w k l)
    (f g : Profile ℝ) :
    let T := fun h => flow realStep n m w.val.1 h w.val.2
    edgeSum k (T f - T g) ≤ edgeSum (k+l) (f-g) := by
  obtain ⟨h,hf,hg,he⟩ := upper_profile f g
  rw [edgeSum_pair _ f g h he]
  exact (edgeSum_le k (flow_order hn hf m w.property) (flow_order hn hg m w.property)).trans
    (add_le_add (compare_ends hn hf hl hr) (compare_ends hn hg hl hr))

end TetrominoDeposition.Cell
