/-
Le Chen. The confined join estimate used at the two radii. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- The D = 3 restriction to ring words from ConditionalJoin. -/
def joinThree (P : Measure Ω) (N : Ω → Counts) (M : Ω → Cell.Bits)
    (L : ℕ) [NeZero L] (B : ℝ → ℝ) (v K p : ℝ) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ z y : ℝ, 1 ≤ y → K*y^p ≤ (t:ℝ) - s →
    let l := (t:ℝ) - s
    let w := B l
    let I := {x : ℤ | |(x:ℝ)-z| ≤ 3*w^2}
    let J := {x : ℤ | |(x:ℝ)-z| ≤ K*w^2*y^p}
    InjOn (fun x : ℤ => (x : ZMod L)) J →
      P.real {ω | ¬ joins I J (v*l-K*w*y^p) (traceRing (sliceWord L (N ω) (M ω) s t))} ≤
        K * Real.exp (-y)

omit [IsProbabilityMeasure P] in
lemma joinThree.one (h : joinThree P N M L B v K p) [IsFiniteMeasure P] :
    ringJoin P N M L B v K p := by
  intro t u htu z y hy hl l w I J hi
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (h t u htu z y hy hl hi)
  intro ω bad good
  apply bad
  have sub : I ⊆ {x : ℤ | |(x:ℝ)-z| ≤ 3*w^2} := by
    intro x hx
    exact le_trans hx (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) (sq_nonneg w))
  exact fun x hx x' hx' => good x (sub hx) x' (sub hx')

/-- Choose these constants before the space and specialize them on the
one realization providing both line inputs. -/
lemma three_constants.{u} (ha : 0 < (α:ℝ)) (hr : firstRatios B t₀ a R)
    (hF : 0 < F) (hc : 0 < c) {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ K p : ℝ, 1 ≤ K ∧ 1 ≤ p ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        fullPenalty P N M v B t₀ F c → fullJoin P N M v B 3 C d →
          ∀ (L : ℕ) [NeZero L], 3 ≤ L → joinThree P N M L B v K p := by
  obtain ⟨K,p,hK,hp,hjoin⟩ :=
    (conditionalJoin.{u} α ha).2 B t₀ a R F c hr hF hc 3 C d (by norm_num) hC hd
  refine ⟨K,p,le_trans (by norm_num) hK,hp,?_⟩
  intro Ω _ P _ N M hm v hpen hj L _ hL t u htu z y hy hl l w I J hi
  obtain ⟨hn,hlow,hring⟩ := hjoin Ω P N M hm hpen hj t u htu z y hy hl
  obtain ⟨mg,_,he,_,_⟩ := hring L hL hi
  refine le_trans (le_of_eq ?_) hlow
  rw [measureReal_compl₀ hn]
  exact (measureReal_compl (μ:=P) mg).trans
    (congrArg (fun p => P.real univ - ENNReal.toReal p) he)

end TetrominoDeposition.Ring.Passages
