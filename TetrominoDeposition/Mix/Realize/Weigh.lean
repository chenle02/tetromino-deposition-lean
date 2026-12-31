/-
Le Chen. The clause `Patch.Windows` for the weights in sticky units. The
price is α times the price of the clocks, and the slack cap is L = log^4(2+n)/d launches.
Book, Chapter 19. After `Exchange/Radii/Systems`, `Windows` and `Weigh`.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
public import TetrominoDeposition.Exchange.Radii.Weigh

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Shells
open Cell (AxisZ Horizon)
open Exchange.Match (hole windows)

variable {X : Diagram Clock} {ζ : ℝ} {good : Set Clock}
  {bad : Ordered.Offers → Set (Cut × Clock)} {n : ℕ} {C : ℝ → ℤ → AxisZ → AxisZ}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs}

variable (X ζ good bad n l) in
/-- The weights of the two experiments. -/
def pairWeights : Ordered.Weights Pairs :=
  Ordered.paired (stickyExperiment X ζ good (bad (l false)) n (l false))
    (stickyExperiment X ζ good (bad (l true)) n (l true))

/-- The weights of the pair, at a clock of the good set. -/
lemma pair_system {z : Pairs} {k : Bool} (h : clockAt z k ∈ good) :
    let s := systemAt C (stickyHor X ζ n) X.N X.B l z k
    pairWeights X ζ good bad n l z k = (X.α * s.capped (cutSlack X n), s.meeting) := by
  intro s
  cases k
  · have h' : z.2.1 ∈ good := h
    simp only [pairWeights, Ordered.paired, Bool.false_eq_true, ite_false, stickyExperiment,
      Ordered.rearrange, stickyFamily, priceFamilyP, ite_eq_left h']
    rfl
  · have h' : z.2.2 ∈ good := h
    simp only [pairWeights, Ordered.paired, ite_true, stickyExperiment,
      Ordered.rearrange, stickyFamily, priceFamilyP, ite_eq_left h']
    rfl

lemma cutSlack_pos (hn : 1 ≤ n) : 0 < cutSlack X n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (pow_pos (Real.log_pos (by linarith)) 4) (Real.sqrt_pos.2 X.pos)

/-- The clause `Patch.Windows` at one radius. -/
theorem age_windows {S : Shells.Variables.Scales} {r D h w : ℝ} {τ : Measure Cut} {R : Type}
    {ch : Clock × Clock → R → Clock × Clock} {shell outer guard ready paths options : Set Pairs}
    [IsProbabilityMeasure X.law] (hC : Translates C) (hF : Fine X.N X.B (stickyHor X ζ n) good)
    (op : Operations C (stickyHor X ζ n) G swap fill)
    (law : OperationLaws C (stickyHor X ζ n) G swap fill X.law τ) (hn : 1 ≤ n) (hr : 0 < r)
    (h0 : 0 < h) (hh : h ≤ 1) (hD : 0 ≤ D * S.W r) :
    let q := pairWeights X ζ good bad n l
    (patch hC (stickyHor X ζ n) X.N X.B l good G X.law swap fill q S r D h w (cutSlack X n) ch
      shell outer guard ready paths options).Windows (Ordered.jointLaw τ X.law) q := by
  intro q
  have hL := cutSlack_pos (X := X) hn
  constructor
  · filter_upwards [law.full] with x hx i h1 h2 h3
    obtain ⟨p1, s1⟩ := work_passes hF hC op h1
    obtain ⟨p2, s2⟩ := work_passes hF hC op h2
    obtain ⟨e1, e2⟩ := weights_eq hL (mul_pos h0 hr) (mul_pos h0 hr) p1.2 p2.2
      (placed_region hC op hr.le hh hD hx false true i)
      (Option.some.inj (s1.symm.trans (h3.trans s2)))
    change value swap q (hole S r D 1) x false i = value swap q (hole S r D 1) x true i
    rw [value_arrange, value_arrange]
    refine (pair_system (C := C) p1.1).trans (Eq.trans ?_ (pair_system (C := C) p2.1).symm)
    exact Prod.ext (congrArg ((X.α : ℝ) * ·) e1) e2
  · intro x y i h1 h2 h3 h4
    obtain ⟨p1, s1⟩ := work_passes hF hC op h1
    obtain ⟨p2, s2⟩ := work_passes hF hC op h2
    have h5 := Option.some.inj (s1.symm.trans (h4.trans s2))
    have g1 : clockAt x i ∈ good := by simpa [arrange] using p1.1
    have g2 : clockAt y i ∈ good := by simpa [arrange] using p2.1
    obtain ⟨e1, e2⟩ := weights_eq hL (mul_pos h0 hr) (mul_pos h0 hr) p1.2 p2.2
      (by simp only [placed_self]; exact h3) h5
    simp only [placed_self] at e1 e2
    refine (pair_system (C := C) g1).trans (Eq.trans ?_ (pair_system (C := C) g2).symm)
    exact Prod.ext (congrArg ((X.α : ℝ) * ·) e1) e2

end TetrominoDeposition.Mix.Realize
