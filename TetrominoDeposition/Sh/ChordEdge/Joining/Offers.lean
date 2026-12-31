/-
Le Chen. P:sh-chord B2. Exchange a path into a box against a flat winner ending at zero. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.JoiningTarget
public import TetrominoDeposition.Sh.ChordEdge.BoxesProof
public import TetrominoDeposition.Sh.Mirror.Exchange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Boxes

lemma exchange : ExchangeFlat := by
  intro n b hn t x y z q p hord hq hp he
  obtain ⟨a,ha,hw⟩ := Mirror.flatExchange n hn b t x y z 0 q p hq hp he hord
  exact ⟨a,ha,by rw [he]; exact hw⟩

/-- For sign s = −1 the outputs are nonnegative and the input is small.
For s = 1 the outputs are nonpositive and the input is large. -/
def Offer (n : Counts) (b : Marks) (t : Time) (v M r s a H : ℝ) : Prop :=
  ∃ x y q : ℤ, y ∈ sites r ∧ s*y ≤ 0 ∧ a*r ≤ s*x ∧
    passage n b 0 t x y = ↑q ∧ r*v - H*M ≤ q

variable {s : ℝ}

lemma towards (hs : s = -1 ∨ s = 1) {x y z : ℤ} (hy : s*y ≤ 0)
    (hx : s*(z:ℝ) < s*x) : (0 ≤ y ∧ x ≤ z) ∨ (y ≤ 0 ∧ z ≤ x) := by
  rcases hs with rfl | rfl
  · left
    constructor
    · exact_mod_cast (show (0:ℝ) ≤ y by linarith)
    · exact_mod_cast (show (x:ℝ) ≤ z by linarith)
  · right
    constructor
    · exact_mod_cast (show (y:ℝ) ≤ 0 by linarith)
    · exact_mod_cast (show (z:ℝ) ≤ x by linarith)

lemma exchange_offer (hs : s = -1 ∨ s = 1) (hH : 0 ≤ H) (hM : 0 ≤ M)
    {ω : Ω} (hn : good (N ω)) (ho : Offer (N ω) (B ω) (chordTime μ r) v M r s a H)
    {z p : ℤ} (hp : passage (N ω) (B ω) 0 (chordTime μ r) z 0 = ↑p)
    (he : (p:ℝ) = chordScore μ N B r 0 0 ω) :
    ∃ x q : ℤ, a*r ≤ s*x ∧ passage (N ω) (B ω) 0 (chordTime μ r) x 0 = ↑q ∧
      r*v - H*M - (X μ N B v r ω + Y μ N B v r ω) ≤ q := by
  obtain ⟨x,y,q,hy,hsy,hx,hq,hu⟩ := ho
  have hy' : r*v - p ≤ Y μ N B v r ω := by rw [he]; exact le_max_left _ _
  rcases le_or_gt (s*(x:ℝ)) (s*z) with h | h
  · have hx' : 0 ≤ X μ N B v r ω := X_nonneg ω
    exact ⟨z,p,hx.trans h,hp,by linarith [mul_nonneg hH hM]⟩
  · obtain ⟨q',hq',hw⟩ := exchange _ _ hn _ _ _ _ _ _ (towards hs hsy h) hq hp he
    change (q:ℝ) + p - chordScore μ N B r 0 y ω ≤ (q':ℝ) at hw
    have hx' : chordScore μ N B r 0 y ω - r*v ≤ X μ N B v r ω :=
      (le_max_left _ _).trans (le_X hy ω)
    exact ⟨x,q',hx,hq',by linarith⟩

end TetrominoDeposition.Sh.ChordEdge.Joining
