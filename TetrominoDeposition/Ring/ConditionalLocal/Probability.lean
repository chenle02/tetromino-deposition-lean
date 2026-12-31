/-
Le Chen. Use the confined join estimate in every cell at its own scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Budget
public import TetrominoDeposition.Ring.ConditionalLocal.Transfer
public import TetrominoDeposition.Ring.ConditionalLocal.Tails
public import TetrominoDeposition.Ring.ConditionalLocal.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
  {B : ℝ → ℝ} {x : ℤ} {v C q U ρ b : ℝ} {s t : Time}

/-- The single line estimate used below is the D = 1, centre x
specialization of the failure bound in ConditionalJoin. -/
def joinEstimate (P : Measure Ω) (N : Ω → Counts) (M : Ω → Cell.Bits)
    (B : ℝ → ℝ) (x : ℤ) (v C q : ℝ) : Prop :=
  ∀ a b : Time, a ≤ b → ∀ u : ℝ, 1 ≤ u → C*u^q ≤ (b:ℝ)-a →
    let l := (b:ℝ)-a
    let r := B l
    let I := {y : ℤ | |(y:ℝ)-x| ≤ 1*r^2}
    let J := {y : ℤ | |(y:ℝ)-x| ≤ C*r^2*u^q}
    P.real {ω | ¬ joins I J (v*l-C*r*u^q) (traceLine (N ω) (M ω) a (Ioc a b))} ≤
      C * Real.exp (-u)

lemma one_cell (hjoin : joinEstimate P N M B x v C q) (hst : s ≤ t)
    (u : ℝ) (hu : 1 ≤ u) (j i : ℕ)
    (hc : let l := ((t:ℝ)-s)/2^j
          C * u^q ≤ l ∧ C * B l * u^q ≤ b * ρ^j ∧ C * (B l)^2 * u^q ≤ b^2) :
    P.real {ω | ¬ home (N ω) (M ω) x {y : ℤ | |(y:ℝ)-x| ≤ b^2} v
      (grid s t j i) (grid s t j (i+1)) (b * ρ^j)} ≤ C * Real.exp (-u) := by
  rw [← cell_duration hst j i] at hc
  obtain ⟨hl,hcost,hr⟩ := hc
  refine le_trans ?_ (hjoin _ _ (grid_mono s t j (Nat.le_succ i)) u hu hl)
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω bad hj
  apply bad
  intro y hy z hz
  rw [mem_singleton_iff] at hy hz
  subst y z
  obtain ⟨r,V,hV,hq,path⟩ := hj x (by simp [sq_nonneg]) x (by simp [sq_nonneg])
  exact ⟨r,V,fun _ h => (hV h).trans hr,(sub_le_sub_left hcost _).trans hq,path⟩

lemma local_bound (hm : MarkedClocks α P N M) (hst : s ≤ t)
    (hv : 0 ≤ v) (hv' : v ≤ 96 * Real.exp 1) (hb : 0 < b)
    (hC : 1 ≤ C) (hU : 1 ≤ U) (hjoin : joinEstimate P N M B x v C q)
    {m k : ℕ} {D K : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hmk : m ≤ k)
    (hl : ((t:ℝ)-s)/2^k ≤ D*b)
    (hc : ∀ j : ℕ, m ≤ j → j ≤ k →
      let l := ((t:ℝ)-s)/2^j
      let u := parameter U j
      C * u^q ≤ l ∧ C * B l * u^q ≤ b * ρ^j ∧ C * (B l)^2 * u^q ≤ b^2)
    (hK : 1 ≤ K) (hcst : totalCost m ρ D ≤ K) :
    let J := {y : ℤ | |(y:ℝ)-x| ≤ b^2}
    let X := fun ω => localData J s t id (N ω) (M ω)
    P.real (X ⁻¹' (reader s t x J v (K*b))ᶜ) ≤ 2 * C * Real.exp (-U) := by
  intro J X
  have hx : x ∈ J := by simp [J,sq_nonneg]
  let f := fun j i ω => home (N ω) (M ω) x J v
    (grid s t j i) (grid s t j (i+1)) (b * ρ^j)
  refine failure_sum hC m k f (X ⁻¹' reader s t x J v (K*b)) ?_ ?_
  · filter_upwards [regular_ae hm.1] with ω hn
    intro good
    apply (line_reader hst hx hv (show 0 ≤ K*b by positivity) _ _ hn).mpr
    exact line_raise (line_from_cells hn hst hx hv hv' hb hr hr' hmk hl good)
      (mul_le_mul_of_nonneg_right hcst hb.le)
  · intro j hj hj' i _
    exact one_cell hjoin hst _ (parameter_one hU j) j i (hc j hj hj')

end TetrominoDeposition.Ring.Returns
