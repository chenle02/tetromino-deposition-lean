/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkWinner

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

def linkValue (v : ℝ → ℝ) (V : ℝ) (l : Time) (x y : ℤ) (C : ℝ) :=
  bestValue v V l ((x:ℝ)-y)-C

def linkFailure (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (V : ℝ)
    (l : Time) (x y : ℤ) (C : ℝ) := missedLink N M l x y (linkValue v V l x y C)

lemma link_extend (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ))
    (hf : LinkTail P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N (marks ∘ M) 0 ≤ g*(V-1))
    (hb : b+g ≤ (α:ℝ)) (hθb : 4*θ ≤ b)
    (hl : 0 < (l:ℝ)) (hh : 0 < h) (hh' : 2*h ≤ (l:ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1) (hk : 12*θ*l*r ≤ h)
    (hd : (d:ℝ) = θ*l) (hu : (u:ℝ) = (1-θ)*l)
    (h₁ : 1 ≤ (d:ℝ)) (h₂ : (d:ℝ) ≤ B) (h₃ : b*u + 12*θ*h/r ≤ a*u)
    (hE : 0 ≤ E) (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*l) :
    let v := velocity P N (marks ∘ M)
    (∀ z : ℤ, |(x:ℝ)-z| ≤ a*u → P.real (linkFailure N M v V u x z C) ≤ E) →
      P.real (linkFailure N M v V l x y (h+C)) ≤ 4*D+E := by
  intro v ih
  have ht : u+d = l := by
    apply NNReal.eq
    rw [NNReal.coe_add,hu,hd]
    ring
  have hs : ∀ w, (b+g)*|w| ≤ v w := fun w =>
    (mul_le_mul_of_nonneg_right hb (abs_nonneg w)).trans (alpha_floor hc ha w)
  have hLip : ∀ p w, |v p-v w| ≤ |p-w| := fun p w =>
    (sharp_tilt hc p w).trans (mul_le_of_le_one_left (abs_nonneg _) α.2.2)
  obtain ⟨p,hp,U,hU,hw,hsafe⟩ := safeVelocityStep v (cell_convex hc) hLip V g b l
    ((x:ℝ)-y) h θ r hV hg hv hs (by linarith [α.2.2]) hθb hl hx hh hh' hθ hθ' hr hr' hk
  obtain ⟨hi,hm⟩ := selection_fresh hc u d y p
  have hb' := four_tests hc hf h₁ h₂ u y hw hU hp hD
  simp only [linkFailure,missed_as_failed] at ih ⊢
  refine extend_delivery hc zero_le (le_self_add.trans_eq ht)
    (G:=fun z => |(x:ℝ)-z| ≤ a*u) (U:=fun z => linkValue v V u x z C)
    hi hm hE ih hb' ?_
  filter_upwards [link_winner hc u d y p U (θ*h)] with ω hn hb'
  obtain ⟨k,hw',hlo,hup⟩ := hn hb'
  rw [ht] at hw'
  rw [hd] at hlo hup
  let z := selectedSite N M u d y p ω
  obtain ⟨hcost,hspeed⟩ := hsafe k ((z:ℝ)-y) hlo hup
  rw [show (x:ℝ)-y-((z:ℝ)-y) = (x:ℝ)-z by ring,← hu] at hcost hspeed
  refine ⟨hspeed.trans h₃,k,hw',?_⟩
  change linkValue v V l x y (h+C) ≤ (k:ℝ)+linkValue v V u x z C
  unfold linkValue
  linarith only [hcost]

end Chord

end TetrominoDeposition.Cell
