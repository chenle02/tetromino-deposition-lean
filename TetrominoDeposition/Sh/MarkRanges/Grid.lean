/-
Le Chen. P:sh-chord A3, Chapter 20. Budget the radii on a regular partition using one common
spatial allowance. Adapted from Cell/GridInputs, GridExpenses and GridPosition.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Pieces

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {sites gains : ℕ → ℤ}

structure Frame (v : ℝ → ℝ) (a b ν R D h B : ℝ) (s : Time)
    (j : ℕ) (f : Finset ℝ) : Prop where
  convex : ConvexOn ℝ univ v
  slope : |b| < a
  time : 0 < (s:ℝ)
  support : supportedAt v b ν
  tests : RangeTests v a b s h R f
  height : 0 < h
  large : 1 ≤ B
  ratio : 1000*B ≤ R
  count : (j:ℝ) ≤ 2*R
  baseWidth : 0 < D
  widthLo : 1 ≤ width v a s b h
  widthHi : width v a s b h ≤ 2*D

def prefixTestsAt (n : Counts) (m : Marks) (v : ℝ → ℝ)
    (o ν R D h B : ℝ) (s : Time) (j : ℕ) (f : Finset ℝ) :=
  ∀ i < j, ∀ w ∈ f, ∀ Z : ℝ, 0 ≤ Z →
    partTest n m v (gridTime s j) ν Z (o+w) (spatialAllowance B h R D Z)
      (gridTime s i) (gridTime s i+s)

lemma grid_radius_centred (hI : Frame (centred v o) a b ν R D h B s j f) (ht : ∀ w ∈ f,
    partTest n m v d ν Z (o+w) E (gridTime s i) (gridTime s i+s))
    (ho : optimalPieces n m (o+b) d s j sites gains) (hi : i < j)
    (hz : ∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ Z)
    (he : 0 ≤ E) (hp : p ∈ gridSet n m d ν s sites gains i) :
    |p-gridPoint d ν s sites (i+1)| ≤
      rangeRadius (width (centred v o) a s b h) (pieceError v (o+b) E s (sites i) (sites (i+1)) (gains i)) h := by
  unfold gridPoint
  unfold gridSet at hp
  rw [grid_succ] at hp ⊢
  exact piece_radius_centred hI.convex hI.slope hI.time hI.height
    (by linarith only [hI.large,hI.ratio]) hI.support hI.tests ht he (grid_weight ho hi)
    (grid_inside hi hz) hp

lemma grid_expenses_centred (hI : Frame (centred v o) a b ν R D h B s j f)
    (ho : optimalPieces n m (o+b) (gridTime s j) s j sites gains)
    (hl : lowerGrid n m v (o+b) h B s j)
    (ht : ∀ i < j, ∀ w ∈ f, partTest n m v (gridTime s j) ν Z (o+w) E (gridTime s i) (gridTime s i+s))
    (hz : ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i, |p| ≤ Z)
    (he : B*h ≤ E) :
    let err := errorList v (o+b) E s sites gains
    let rad := radiusList (width (centred v o) a s b h) h err
    (∀ i < j, 0 ≤ err i) ∧ (∑ i ∈ Finset.range j, err i) ≤ 3*j*E ∧
    (∀ i < j, 0 ≤ rad i) ∧ (∑ i ∈ Finset.range j, rad i) ≤ 8*j*(E/h)*width (centred v o) a s b h ∧
    ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i,
      |p-gridPoint (gridTime s j) ν s sites (i+1)| ≤ rad i := by
  intro err rad
  have he' := (le_mul_of_one_le_left hI.height.le hI.large).trans he
  have he₀ := hI.height.le.trans he'
  have h₁ (i) (hi : i < j) : 0 ≤ err i :=
    he₀.trans (whole_piece_centred (ht i hi) hI.tests.own (grid_weight ho hi) (grid_inside hi hz)).1
  have h₂ : (∑ i ∈ Finset.range j, err i) ≤ 3*j*E :=
    sum_piece_errors ho (le_trans hl
      (add_le_add_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)) _))
  refine ⟨h₁,h₂,fun i hi => radius_nonneg (zero_lt_one.trans_le hI.widthLo)
    (h₁ i hi) hI.height,sum_piece_radii hI.widthLo hI.height he' h₂,?_⟩
  exact fun i hi _ hp => grid_radius_centred hI (ht i hi) ho hi hz he₀ hp

lemma grid_position_centred (hd : exactDepth n) (hI : Frame (centred v o) a b ν R D h B s j f)
    (ho : optimalPieces n m (o+b) (gridTime s j) s j sites gains)
    (hl : lowerGrid n m v (o+b) h B s j) (ht : prefixTestsAt n m v o ν R D h B s j f) :
    ∀ i < j, ∀ p ∈ gridSet n m (gridTime s j) ν s sites gains i, |p| ≤ R^4*D := by
  obtain ⟨Z,hz,hpos,hmin⟩ := least_grid_bound hd m (gridTime s j) ν s sites gains j
  have hr : 1 ≤ R := by linarith only [hI.large,hI.ratio]
  let E := spatialAllowance B h R D Z
  have he : B*h ≤ E := allowance_ge hI.large hI.height hr hI.baseWidth hz
  have hu := grid_expenses_centred hI ho hl (fun i hi w hw => ht i hi w hw Z hz) hpos he
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hu
  have hc := grid_chain (gridPoint (gridTime s j) ν s sites)
    (fun i hi => grid_first ho hi ν) h₃
  simp only [grid_end ho,abs_zero,add_zero] at hc
  have h₄ := hmin _ (Finset.sum_nonneg (fun i hi => h₁ i (Finset.mem_range.mp hi))) hc
  have h₅ := absorb_radii hI.large hI.ratio hI.count hI.baseWidth hI.widthLo
    hI.widthHi hI.height hz (h₄.trans h₂)
  exact fun i hi p hp => (hpos i hi p hp).trans h₅

end TetrominoDeposition.Sh.Link.MarkRanges
