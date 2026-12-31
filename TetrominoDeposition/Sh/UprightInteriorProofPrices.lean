/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Finite maxima
and contender lists at the normalized bar payment. Adapted from Shells, Contenders,
Diameter.Prices, Diameter.Lists.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorTarget
public import TetrominoDeposition.Shells.Interior.Proof
public import TetrominoDeposition.Sh.UprightBandsProofTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

/-- Integer units for the finite exterior tables and normalized payment for comparisons. -/
abbrev History.barNum (p : History) := Bar.historyReward p
abbrev History.barPay (p : History) := Sh.Upright.pay p

namespace Interior.BarIn

open Diameter (Layout slab)
section

variable (P : History → Prop) (f : Price)

def Scores (p : History) (s : ℝ) : Prop :=
  P p ∧ ∃ r, f p.start p.finish r ∧ s = r + p.barPay

def Maximum (m : WithBot ℝ) : Prop :=
  Best {s | ∃ p, Scores P f p s} m

def Slack (p : History) (a : ℝ) : Prop :=
  ∃ m s : ℝ, Maximum P f ↑m ∧ Scores P f p s ∧ a = m - s

def Contender (a : ℝ) (p : History) : Prop :=
  ∃ d, Slack P f p d ∧ d ≤ a

end

variable {m : ℕ} {l : Layout m} {x y : ℤ} {s : ℝ} {p : History}
  {r : Fin m → ℝ} {P : History → Prop}

lemma scores_iff : Scores P (l.price r) p s ↔
    P p ∧ ∃ i, l.admits i p.start p.finish ∧ s = r i + p.barPay := by
  constructor
  · rintro ⟨hp,u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Layout.price_iff.mp hu
    exact ⟨hp,i,hi,rfl⟩
  · rintro ⟨hp,i,hi,rfl⟩
    exact ⟨hp,_,Layout.price_iff.mpr ⟨i,hi,rfl⟩,rfl⟩

lemma maximum_iff {f : Price} :
    Maximum P f ↑s ↔ (∃ p, Scores P f p s) ∧
      ∀ q u, Scores P f q u → u ≤ s := by
  constructor
  · rintro (⟨_,h⟩ | ⟨u,hu,h⟩)
    · exact (WithBot.coe_ne_bot h).elim
    · obtain rfl := WithBot.coe_eq_coe.mp h
      exact ⟨hu.1,fun q t hq => hu.2 ⟨q,hq⟩⟩
  · rintro ⟨hp,h⟩
    exact Or.inr ⟨s,⟨hp,fun u ⟨q,hq⟩ => h q u hq⟩,rfl⟩

lemma maximum_unique {f : Price} {u : ℝ}
    (hs : Maximum P f ↑s) (hu : Maximum P f ↑u) : s = u := by
  obtain ⟨⟨p,hp⟩,h⟩ := maximum_iff.mp hs
  obtain ⟨⟨q,hq⟩,h'⟩ := maximum_iff.mp hu
  exact le_antisymm (h' _ _ hp) (h _ _ hq)

lemma contender_at {f : Price} {b : ℝ} (hs : Maximum P f ↑s) :
    Contender P f b p ↔ ∃ u, Scores P f p u ∧ s-u ≤ b := by
  constructor
  · rintro ⟨d,⟨t,u,ht,hp,rfl⟩,hd⟩
    exact ⟨u,hp,by rwa [maximum_unique hs ht]⟩
  · rintro ⟨u,hp,hu⟩
    exact ⟨_,⟨s,u,hs,hp,rfl⟩,hu⟩

def WideAt (a T b w : ℝ) (c : Layer) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  let U := Contender (slab a T X) (l.price r) b
  ∃ p q, U p ∧ U q ∧ p.On none c ∧ q.On none c ∧ w < |(p.site c : ℝ) - q.site c|

/-- One event over every ordinary layer, including random launch times. -/
def Wide (a T b w : ℝ) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∃ c, WideAt a T b w c l r X

/-- The maximum is attained. A contender includes its own offer. -/
lemma contender_iff {P : History → Prop} {f : Price} {d : ℝ} {p : History} :
    Contender P f d p ↔ P p ∧
      ∃ s M : ℝ, Sh.Upright.scored f p s ∧
        IsGreatest {z | ∃ q, P q ∧ Sh.Upright.scored f q z} M ∧ M - s ≤ d := by
  constructor
  · rintro ⟨_,⟨M,s,hM,⟨hp,hs⟩,rfl⟩,hd⟩
    obtain ⟨⟨q,hq⟩,h⟩ := maximum_iff.mp hM
    exact ⟨hp,s,M,hs,⟨⟨q,hq⟩,fun _ ⟨r,hr⟩ => h _ _ hr⟩,hd⟩
  · rintro ⟨hp,s,M,hs,hM,hd⟩
    exact ⟨_,⟨M,s,.inr ⟨M,hM,rfl⟩,⟨hp,hs⟩,rfl⟩,hd⟩

lemma wide_eq (a T d w : ℝ) :
    Wide a T d w l = Sh.Upright.Priced.Wide a T d w l := by
  funext r X
  simp only [Wide, WideAt, Sh.Upright.Priced.Wide, Sh.Upright.Priced.WideAt,
    Sh.Upright.Priced.Near, Sh.Upright.Priced.Scores, contender_iff]

end Interior.BarIn

end TetrominoDeposition.Shells
