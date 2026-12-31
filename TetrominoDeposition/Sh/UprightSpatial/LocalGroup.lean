/- Le Chen. I5, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/LocalGroup.lean. -/
module

public import TetrominoDeposition.Sh.UprightSpatial.LocalTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

variable {V : ℝ → ℝ} {K c R b : ℝ}

/-- Test all site and slope pairs in a single region of the clock field.
The two windows used at a comparison need not have the same duration. -/
lemma group_test (H : Bounds.{u} V K c) (hR : 1 ≤ R) (hb : 0 < b) (hb' : b ≤ 1)
    {s t : Time} (hst : s ≤ t) (hr : ((t-s : Time) : ℝ) ≤ R)
    (J : Finset ℤ) (U : Finset ℝ) (hU : ∀ a ∈ U, |a| ≤ 1/2) (k : ℕ) (hk : 73*R ≤ k)
    {A : Tag → Set Time}
    (hA : ∀ i ∈ J, ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc s t ⊆ A p) :
    ∃ F : Set ClockField, IsLocal A F ∧
      (∀ n : Counts, good n → fieldOf n full ∉ F → ∀ i ∈ J, ∀ a ∈ U,
        ¬ chain n s k i (Ioc s t) ∧
        |straight n s t a i - ((t-s : Time) : ℝ) * V a| ≤ b*R) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        P.real {ω | fieldOf (N ω) full ∈ F} ≤
          (J.card : ℝ) * U.card * (K * (1+R) * Real.exp (-(c*b^2*R))) := by
  let I := J ×ˢ U
  have test (p : ↥I) := straight_local hst p.val.1 k
    (hA _ (Finset.mem_product.mp p.property).1) p.val.2 (((t-s : Time) : ℝ) * V p.val.2) (b*R)
  choose F hF he using test
  refine ⟨⋃ p, F p,IsLocal.iUnion hF,?_,?_⟩
  · intro n hn h i hi a ha
    let p : ↥I := ⟨(i,a),Finset.mem_product.mpr ⟨hi,ha⟩⟩
    have hn' := mt (he p n hn).mpr (fun hx => h (mem_iUnion.mpr ⟨p,hx⟩))
    exact ⟨(not_or.mp hn').1,le_of_not_gt (not_or.mp hn').2⟩
  intro Ω _ P _ N hn
  let D := fun p : ↥I => {ω | fieldOf (N ω) full ∈ F p}
  have hd : {ω | fieldOf (N ω) full ∈ ⋃ p, F p} = ⋃ p ∈ (Finset.univ : Finset ↥I), D p := by
    ext ω
    simp [D]
  rw [hd]
  have hcard : ((Finset.univ : Finset ↥I).card : ℝ) = (J.card : ℝ)*U.card := by
    simp [I]
  rw [← hcard]
  refine Competition.union_real _ _ fun p _ => ?_
  refine le_trans (real_event_le ?_)
    (H Ω P N hn R b hR hb hb' s t hst hr p.val.2
      (hU _ (Finset.mem_product.mp p.property).2) p.val.1 k hk)
  filter_upwards [(depth_and_good hn).2] with ω hω
  exact (he p _ hω).mp

end TetrominoDeposition.Sh.Upright.BarTest
