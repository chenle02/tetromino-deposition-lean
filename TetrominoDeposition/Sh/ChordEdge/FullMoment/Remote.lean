/-
Le Chen. P:sh-chord B5. Confinement of split sites by the full reach and its two tails. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Box
public import TetrominoDeposition.Sh.ReachTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open Boxes (sites)

def remote (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (r : ℝ) : Set Ω :=
  ⋃ y ∈ sites r,
    {ω | 2*r ≤ (chordRight (N ω) (B ω) (chordTime μ r) y : ℝ)} ∪
    {ω | 2*r ≤ (chordLeft (N ω) (B ω) (chordTime μ r) y : ℝ)}

lemma site_count (hr : 1 ≤ r) : ((sites r).card : ℝ) ≤ 3*r := by
  rw [sites,Edge.card_box]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ r by linarith)]

lemma remote_bound (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hr : 1 ≤ r) :
    P.real (remote μ N B r) ≤ 12*r * Real.exp (-(r/16)) := by
  have hr' := zero_lt_one.trans_le hr
  have ho (y : ℤ) {R : Counts → Marks → Time → ℤ → ℕ}
      (hR : R ∈ ({chordRight,chordLeft} : Set _)) :
      P.real {ω | 2*r ≤ (R (N ω) (B ω) (chordTime μ r) y : ℝ)} ≤
        2 * Real.exp (-(r/16)) := by
    have h := (Reach.reach_bounds hμ hc hr' y hR).2.2.2 r hr'
    rw [show r^2/r = r by field_simp,min_self,show -(1/16:ℝ)*r = -(r/16) by ring] at h
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
    intro ω hw
    change 2*r ≤ (R (N ω) (B ω) (chordTime μ r) y : ℝ) at hw
    change r ≤ |(R (N ω) (B ω) (chordTime μ r) y : ℝ) - r|
    exact le_trans (by linarith only [hw]) (le_abs_self _)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hu (y : ℤ) (_ : y ∈ sites r) :
      P.real ({ω | 2*r ≤ (chordRight (N ω) (B ω) (chordTime μ r) y : ℝ)} ∪
        {ω | 2*r ≤ (chordLeft (N ω) (B ω) (chordTime μ r) y : ℝ)}) ≤
        4 * Real.exp (-(r/16)) := by
    refine (measureReal_union_le _ _).trans ?_
    linarith only [ho y (.inl rfl),ho y (.inr rfl)]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (site_count hr) (by positivity)).trans_eq (by ring)

lemma site_of_abs {z : ℤ} (hz : |(z:ℝ)| ≤ r) : z ∈ sites r := by
  have h : (z.natAbs : ℝ) ≤ r := by simpa using hz
  apply Edge.mem_box_of_abs_le
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_floor h)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma inside {ω : Ω} {y z : ℤ} (hn : good (N ω)) (hr : 0 ≤ r)
    (hy : y ∈ sites r) (h : ω ∉ remote μ N B r) (ht : t ≤ chordTime μ r)
    (hz : passage (N ω) (B ω) t (chordTime μ r) z y ≠ ⊥) :
    |(z:ℝ)| ≤ 3*r := by
  have hR : (chordRight (N ω) (B ω) (chordTime μ r) y : ℝ) < 2*r :=
    lt_of_not_ge fun h' => h (mem_iUnion₂.mpr ⟨y,hy,.inl h'⟩)
  have hL : (chordLeft (N ω) (B ω) (chordTime μ r) y : ℝ) < 2*r :=
    lt_of_not_ge fun h' => h (mem_iUnion₂.mpr ⟨y,hy,.inr h'⟩)
  have he := chordReachLaw.{0}.1 (N ω) hn (B ω) y
  have hmem := he.2 _ _ ht (show z ∈ {x | passage (N ω) (B ω) t
    (chordTime μ r) x y ≠ ⊥} from hz)
  rw [he.1] at hmem
  have h₁ := (Int.cast_le (R := ℝ)).mpr hmem.1
  have h₂ := (Int.cast_le (R := ℝ)).mpr hmem.2
  push_cast at h₁ h₂
  have h₃ := abs_le.mp ((Edge.abs_le_of_mem_box hy).trans (Nat.floor_le hr))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Sh.ChordEdge.FullMoment
