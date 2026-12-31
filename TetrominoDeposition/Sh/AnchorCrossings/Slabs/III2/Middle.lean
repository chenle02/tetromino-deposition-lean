/- Le Chen. III.2, Chapter 20. From a route on the recentered clocks to the middle of a
two-sided join. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Transfer
public import TetrominoDeposition.Ring.Join.Long

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Graphical Cell Ring.Join PanelShift

/-- The moving-target estimate with square reward. The integer route
counter counts stays, so the score uses the entire word length instead. -/
def Track (v : ℝ) (B : ℝ → ℝ) (c C t₁ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}, Clocks P N →
    ∀ {l top : Time}, t₁ ≤ (l : ℝ) → 0 < B l → ∀ {m : ℕ}, (m : ℝ) * l ≤ top →
    ∀ (y : ℕ → ℝ) (x₀ : ℤ), (∀ i < m, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2) →
    |y 0 - x₀| / B l ^ 2 ≤ c * m / 4 → ∀ ρ T : ℝ,
    P {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), Route (N ω) (marks full)
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ cs.length} ≤
      followK c C * ENNReal.ofReal (Real.exp (-(followLam c C * (ρ / B l ^ 2)))) +
        ENNReal.ofReal C ^ m * ENNReal.ofReal (Real.exp (-(c / B l * T)))

lemma middle_path {n : Counts} {X : AxisZ} {r v T : ℝ} {s t : Time}
    {x y q : ℤ} {cs : List ℤ} (hn : good n) (ha : Plane.Aligned n X r)
    (hst : s ≤ t) (h : Route n (marks full) s x (Ioc s t) cs y q)
    (hc : v * ((t:ℝ) - s) - T ≤ cs.length) :
    Plane.Reach X v (before (r - t)) (before (r - s)) x y T := by
  obtain ⟨p,hp,hx,hy,_,hpay⟩ := (Anchor.moves_iff hn hst).mp
    (show moves 1 n full s x (Ioc s t) cs y (cs.length : ℝ) from
      ⟨⟨q,h⟩,by simp [reward]⟩)
  have hp' : Diameter.panel (-(t:ℝ)) ((t:ℝ)-s) (Anchor.axis n) p := by
    rw [Diameter.panel, show -(t:ℝ) + ((t:ℝ)-s) = -(s:ℝ) by ring]
    exact hp
  have moved := move_panel (b := r - t) (Y := X) (fun u hu z => by
    have hl := ha (-(t:ℝ)+u) (by linarith [hu.2,s.coe_nonneg]) z
    rw [show -(t:ℝ)+u+r = r-t+u by ring] at hl
    exact hl) hp'
  rw [Diameter.panel,show r-(t:ℝ)+((t:ℝ)-s) = r-s by ring] at moved
  refine ⟨_,moved,hx,(Plane.carry_finish _ p).trans hy,?_⟩
  rw [Plane.carry_cost,cost,History.duration,hp.2.1,hp.2.2]
  change v * (-(s:ℝ) - -(t:ℝ)) - pay p ≤ T
  change pay p = (cs.length : ℝ) at hpay
  linarith

/-- The failures that we test on the left and right short windows. -/
def endBad {Ω : Type*} (f : Ω → AxisZ) (v : ℝ) (B : ℝ → ℝ) (D C k e z u t : ℝ) : Set Ω :=
  {ω | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
    e ≤ time a → time b ≤ e + D*t → t/2 ≤ time b - time a → time b - time a ≤ 2*t →
    |(x:ℝ)-z| ≤ D*B t^2 → |(y:ℝ)-z| ≤ D*B t^2 →
    Plane.Reach (f ω) v a b x y (C*B t*u^k)}

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
