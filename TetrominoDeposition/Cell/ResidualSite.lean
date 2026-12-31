/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PriceAtCut
public import TetrominoDeposition.Cell.JoinAtCut
public import TetrominoDeposition.Cell.PrescribedShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

def FinishBound (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (T b V q : ℝ) :=
  let v := velocity P N (marks ∘ M)
  ∀ t : Time, tp T 420 ≤ (t:ℝ) → (t:ℝ) ≤ tp T 801 →
    ∀ x y : ℤ, |(x:ℝ)-y| ≤ b*t →
      P.real (missedLink N M t x y (bestValue v V t ((x:ℝ)-y)-tp T 430)) ≤ T^(-10*q)

lemma finish_bound (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hb : 0 < b)
    (hb' : b < (α:ℝ)) (hV : 1 < V)
    (hv : velocity P N (marks ∘ M) 0 ≤ (((α:ℝ)-b)/2)*(V-1)) (hq : 8 ≤ q) :
    ∀ᶠ T : ℝ in atTop, FinishBound P N M T b V q := by
  filter_upwards [velocityRun α ha Ω P N M hc b V q hb hb' hV hv hq] with T h
  intro t hl hs x y hx
  unfold tp at hl ⊢
  rw [show (420:ℝ)/1000 = 42/100 by norm_num] at hl
  rw [show (430:ℝ)/1000 = 43/100 by norm_num]
  exact (h t hl hs x y hx).2

lemma residual_site (hc : MarkedClocks α P N M) (ht : 1 ≤ T)
    (hl : tp T 712/2 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ tp T 801) (hs : 0 < (s:ℝ))
    (hg : 0 < g) (hb : leftRate (velocity P N (marks ∘ M)) a + g ≤ b) (hV : a+1 ≤ V)
    (h₁ : 114*tp T 510 ≤ g*tp T 609) (h₂ : 57*tp T (-45) ≤ tp T (-3))
    (h₃ : 2*tp T 420 ≤ tp T 712) (hf : FinishBound P N M T b V q)
    (hw : |w| < a) (hρ : tp T (-3) ≤ edgeDist a w)
    (he : tp T 440 ≤ e) (he' : e ≤ tp T 510)
    (hE : 0 ≤ E) (hE' : E ≤ tp T 510) (hE'' : E ≤ tp T 5*e)
    (hmargin : ∀ d ∈ Ioc (0:ℝ) 1, leftRate (velocity P N (marks ∘ M)) a+g*d^2 ≤
      leftRate (velocity P N (marks ∘ M)) (a+d)) :
    let v := velocity P N (marks ∘ M)
    ∀ z, atBudget v a w e E s x l z →
      P.real (missedLink N M l x z (remainingValue v a e s x l z-2*e)) ≤ T^(-10*q) := by
  intro v z hz
  obtain ⟨h₄,h₅⟩ := value_at_cut ht hl hs hg hb hV h₁ h₂ hw hρ he he'
    hE hE' hE'' (cell_convex hc) (cell_even hc) hmargin hz
  exact (measureReal_mono (missed_mono N M l x z h₅)).trans
    (hf l (by linarith only [hl,h₃]) hu x z h₄)

end Chord

end TetrominoDeposition.Cell
