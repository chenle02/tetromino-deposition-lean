/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.BondsTarget
public import TetrominoDeposition.Cell.CellTiltClosure
public import TetrominoDeposition.Exchange.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {s t : Time} {x y a b : ℤ}
  {f g h : Profile ℝ} {w : Window} {k l : ℕ} {u v : ℝ}

/-- Propagate the ordering of spatial differences through one time window. -/
lemma flow_order (hn : good n) (hm : Monotone (f-g)) (m : Marks) (hst : s ≤ t) :
    Monotone (flow realStep n m s f t - flow realStep n m s g t) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  simp only [Pi.sub_apply]
  obtain ⟨⟨xs,i,p⟩,hx,ex⟩ := (profile_max (s:=s) (t:=t) (y:=x) (b:=m) hn f).1
  obtain ⟨⟨ys,j,q⟩,hy,ey⟩ := (profile_max (s:=s) (t:=t) (y:=y) (b:=m) hn g).1
  have at_left := (profile_max (s:=s) (t:=t) (y:=x) (b:=m) hn g).2
  have at_right := (profile_max (s:=s) (t:=t) (y:=y) (b:=m) hn f).2
  change f i + p = _ at ex
  change g j + q = _ at ey
  rcases le_total i j with hij|hji
  · have hl : g i + p ≤ _ := at_left ⟨(xs,i,p),hx,rfl⟩
    have hr : f j + q ≤ _ := at_right ⟨(ys,j,q),hy,rfl⟩
    have hd : f i - g i ≤ f j - g j := hm hij
    linarith
  · obtain ⟨xl,yr,a,b,ha,hb,he⟩ :=
      Exchange.exchangeStarts n m hn.1 s t hst x y hlt xs ys i j p q hx hy hji
    have hl : g j + a ≤ _ := at_left ⟨(xl,j,a),ha,rfl⟩
    have hr : f i + b ≤ _ := at_right ⟨(yr,i,b),hb,rfl⟩
    have eq : (a:ℝ) + b = p + (q:ℝ) := by exact_mod_cast he
    linarith

end TetrominoDeposition.Cell
