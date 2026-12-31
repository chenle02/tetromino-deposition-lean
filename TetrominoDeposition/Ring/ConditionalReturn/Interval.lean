/-
Le Chen. The upper tail on a translated window and the joint exceptional set. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Lower
public import TetrominoDeposition.Ring.ConditionalReturn.Upper
public import TetrominoDeposition.Ring.ConditionalReturn.WordLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p b w u t₀ a R A c : ℝ} {s t : Time} {j : ℕ}

attribute [local instance] Lift.wordSpace Lift.wordSingleton

omit [IsProbabilityMeasure P] in
lemma slice_meas (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) (s t : Time) :
    Measurable (fun ω => sliceWord L (N ω) (M ω) s t) :=
  (window_word_meas L s t).comp (hm.1.1.prodMk hm.2.1)

/-- The marked stream is restarted after the random number of launches
through the lower cut. Apply the full-duration bound to the new word. -/
lemma upper_window (hL : 3 ≤ L) (ha : 0 < (α:ℝ)) (hm : MarkedClocks α P N M)
    (hv : v = Cell.velocity P N (Cell.marks ∘ M) 0) (hp : fullPenalty P N M v B t₀ A c)
    (hst : s ≤ t) (hs : t₀ ≤ (t:ℝ)-s) (hb : 0 < B ((t:ℝ)-s)) (z : ℝ) (hu : 1 ≤ u) :
    let T := (t:ℝ)-s
    let b := B T
    P.real {ω | ∃ x : ℤ, |(x:ℝ)-z| ≤ b^2 ∧
      u*b < run (sliceWord L (N ω) (M ω) s t) 0 (x : ZMod L) - v*T} ≤
        A * Real.exp (-(c*u)) := by
  rw [← NNReal.coe_sub hst] at hs hb ⊢
  intro T b
  let E := {W : List (Letter L) | ∃ x : ℤ, |(x:ℝ)-z| ≤ b^2 ∧
    u*b < run W 0 (x : ZMod L) - v*T}
  have he := (word_law L hm hst).measure_mem_eq (to_countable E).measurableSet
  exact le_trans (le_of_eq (congrArg ENNReal.toReal he)) (upper hL ha hm hv hp hs hb z hu)

/-- Simultaneous good event on an interval of radius b². The upper
height allows arbitrary starting residues and winding. -/
def controlled (z b m e : ℝ) (W : List (Letter L)) : Prop :=
  binReturns z b b (m-e) W ∧
    ∀ x : ℤ, |(x:ℝ)-z| ≤ b^2 → run W 0 (x : ZMod L) - m ≤ e

lemma interval_tail (ha : 0 < (α:ℝ)) (hm : MarkedClocks α P N M)
    (hv : v = Cell.velocity P N (Cell.marks ∘ M) 0)
    (hpen : fullPenalty P N M v B t₀ A c) (h : ringJoin P N M L B v K p)
    (hr : firstRatios B t₀ a R) (hK : 1 ≤ K) (hp : 1 ≤ p)
    (hA : 0 < A) (hL : 3 ≤ L) (hst : s ≤ t) (hT : t₀ ≤ (t:ℝ)-s)
    (hw : (B ((t:ℝ)-s))^2 ≤ (L:ℝ)) {D r : ℝ} (hD : 1 ≤ D)
    (hvb : v ≤ D * B ((t:ℝ)-s)) (z : ℝ) (hu : 1 ≤ u) (ht : t₀ ≤ (2:ℝ)^j)
    (hk : K*u^p ≤ 2^j) (hg : 32*K*R*u^p ≤ ((2:ℝ)^j)^a)
    (hl : 4^j * Real.exp (-u) ≤ Real.exp (-(r*j)))
    (he : Real.exp (-(c*4^j)) ≤ Real.exp (-(r*j))) :
    let T := (t:ℝ)-s
    let b := B T
    P.real {ω | ¬ controlled z b (v*T) (D*b*4^j) (sliceWord L (N ω) (M ω) s t)} ≤
      (6*K+A) * Real.exp (-(r*j)) := by
  intro T b
  have hb : 0 < b := hr.2.2.2.1 T hT
  have hlo := lower hm h hr hK hp hst hT hw hD hvb z hu ht hk hg
  have hhi := upper_window hL ha hm hv hpen hst hT hb z
    (one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 4))
  rw [add_mul]
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    ((measureReal_union_le _ _).trans (add_le_add
      (hlo.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
      (hhi.trans (mul_le_mul_of_nonneg_left he hA.le))))
  intro ω bad
  by_contra none
  apply bad
  refine ⟨of_not_not fun n => none (Or.inl n),?_⟩
  intro x hx
  have hle : (4:ℝ)^j * b ≤ D*b*4^j := by
    rw [mul_comm (D*b)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb.le hD) (by positivity)
  exact le_of_not_gt fun high => none (Or.inr ⟨x,hx,hle.trans_lt high⟩)

end TetrominoDeposition.Ring.Returns
