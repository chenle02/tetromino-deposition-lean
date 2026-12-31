/-
Le Chen. A failure at the large radius is still seen after new clocks in a
smaller cylinder. Book, Chapter 16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsKeep
public import TetrominoDeposition.Exchange.OptionsFailPrices
public import TetrominoDeposition.Exchange.OptionsPricesTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

/-- The sites of p at the times from a to a+t lie within w of y. -/
def StaysIn (a t y w : ℝ) (p : History) : Prop :=
  ∀ c, p.On none c → time c ∈ Icc a (a+t) → p.site c ∈ siteWindow y w

/-- g is the best arrival at the face a plus the best free continuation from a+t. -/
def PricesAt (N a t : ℝ) (Y : AxisZ) (f : Rewards) (j : Bool) (g : ℤ → ℤ → WithBot ℝ) : Prop :=
  ∀ i k, ∃ A Z : WithBot ℝ, Maximum (Into Y a i) (Faces (f j).1 free) A ∧
    Maximum (OutOf Y N (a+t) k) (Faces free (f j).2) Z ∧ g i k = A + Z

/-- A failure of p and q in [a,a+t] with room beside [lo,hi]: no meeting in an interval
longer than hi-lo by 2l, or a distance above h at a layer outside the box. -/
def FailsBeside (a t lo hi h l : ℝ) (p q : History) : Prop :=
  (∃ x z : ℝ, a ≤ x ∧ z ≤ a+t ∧ 2*l + (hi-lo) ≤ z-x ∧
    ∀ c, time c ∈ Ioo x z → ¬ p.MeetsAt q none c) ∨
  ∃ c, p.On none c ∧ q.On none c ∧ time c ∈ Icc a (a+t) ∧
    (c ≤ before lo ∨ after hi ≤ c) ∧ h < |(p.site c:ℝ) - q.site c|

/-- The small cylinder [lo,hi] about (·,y') has new clocks in Y (`Replaced`). The large one
is [a,a+t] about y, with outer radius V and test radius w. Two old paths of slack e
that fail beside the small cylinder give a failure in Y, at the slack of M7. -/
def ChildSupply : Prop :=
  ∀ (v N r W K C C₀ A D b u lo hi : ℝ) (y' : ℤ) (F : Set ℤ) (X Y : AxisZ) (f : Rewards)
    (L R : Bool → History) (i k : Bool → ℤ) (s s' : Bool → ℝ),
    Replaced v N r W K C C₀ A D b u lo hi y' F X Y f L R i k s s' → FiniteSearch Y →
    ∀ (a t y V w h l e : ℝ) (j : Bool) (g : ℤ → ℤ → WithBot ℝ),
      0 ≤ a → a+t ≤ N → a ≤ lo → hi ≤ a+t → 0 < l → w ≤ V →
      C₀*W + |(y':ℝ)-y| ≤ w → StaysIn a t y w (L j) → StaysIn a t y w (R j) →
      PricesAt N a t Y f j g →
      ∀ p q : History, Contender (whole N X) (price f j) e p →
        Contender (whole N X) (price f j) e q → StaysIn a t y w p → StaysIn a t y w q →
        FailsBeside a t lo hi h l p q →
        PriceFail a t y V w (e + (2*D + 5*(C₀*b))) h l (pairPrice g) Y

end TetrominoDeposition.Exchange
