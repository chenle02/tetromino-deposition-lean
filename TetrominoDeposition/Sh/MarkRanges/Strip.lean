/-
Le Chen. P:sh-chord A3, Chapter 20. Strip covers and single-site tests at the absolute tilt.
Adapted from Cell/SpatialIntervals, SpatialUnion, StripCover, TwoOutputTest and StripSites.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Dyadic
public import TetrominoDeposition.Sh.Many.Closure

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

def highStrip (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (t s : Time)
    (w J e X : ℝ) :=
  Many.outputs N M t s w (fun z => (z:ℝ) ∈ Icc X (X+J)) ((s:ℝ)*v w+56*e)

def stripEstimate (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (v : ℝ → ℝ) (s : Time) (w J e B : ℝ) :=
  ∀ (t : Time) (X p : ℝ), 1 ≤ p →
    P.real (highStrip N M v t s w J (p*e) X)*p^2 ≤ B

lemma spatial_union_jar (hb : stripEstimate P N M v s w J e B) (hJ : 0 < J)
    (he : 0 < e) (hB : 0 ≤ B) (ν : ℝ) (d t : Time) :
    P.real (outsideStrip N M v d ν J w e t s) ≤ 4*B := by
  let X := ν*((d:ℝ)-((t+s:Time):ℝ))
  let F := fun i : ℕ => highStrip N M v t s w J (((i:ℝ)+1)*e)
  let G := fun i : ℕ => F i (X+i*J) ∪ F i (X-((i:ℝ)+1)*J)
  have h₁ (i : ℕ) : P.real (G i)*((i:ℝ)+1)^2 ≤ 2*B := by
    have hp : (1:ℝ) ≤ (i:ℝ)+1 := by simp
    have h₂ := hb t (X+i*J) _ hp
    have h₃ := hb t (X-((i:ℝ)+1)*J) _ hp
    refine (mul_le_mul_of_nonneg_right (measureReal_union_le _ _) (sq_nonneg _)).trans ?_
    rw [add_mul,two_mul]
    exact add_le_add h₂ h₃
  have h₂ := square_union G (by positivity) h₁
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at h₂
  refine (measureReal_mono ?_).trans h₂
  intro ω h
  change ¬ spatialTest _ _ _ _ _ _ _ _ _ _ at h
  unfold spatialTest at h
  push Not at h
  obtain ⟨Z,hZ,y,hy,hh⟩ := h
  obtain ⟨i,hi,hi'⟩ := spatial_index hJ (show |(y:ℝ)-X| ≤ Z from hy)
  have hp : (s:ℝ)*v w + 56*(((i:ℝ)+1)*e) <
      lineScore (N ω) (M ω) y (spanWindow t s) .output w := by
    linarith only [hh,mul_le_mul_of_nonneg_left hi he.le,
      mul_nonneg he.le (div_nonneg hZ hJ.le),he]
  exact mem_iUnion.mpr ⟨i,hi'.imp (fun hl => ⟨y,hl,hp⟩) (fun hr => ⟨y,hr,hp⟩)⟩

lemma tile_strip_jar (hJ : 0 ≤ J) (hD : 0 < D) (hB : 0 ≤ B) (X : ℝ)
    (hu : ∀ Y : ℝ, P.real (highStrip N M v t s w D e Y)*p^2 ≤ B) :
    P.real (highStrip N M v t s w J e X)*p^2 ≤ (J/D+1)*B := by
  let I := Finset.range (⌊J/D⌋₊+1)
  let G := fun i : ℕ => highStrip N M v t s w D e (X+i*D)
  have h : (I.card:ℝ) ≤ J/D+1 := by
    simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg hJ hD.le)) _
  refine le_trans (weighted_cover I G ?_ (fun i _ => hu _))
    (mul_le_mul_of_nonneg_right h hB)
  rintro ω ⟨z,hz,hh⟩
  let i := ⌊((z:ℝ)-X)/D⌋₊
  have hi : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hz.2]) hD.le)))
  have hl : (i:ℝ)*D ≤ (z:ℝ)-X := (le_div_iff₀ hD).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.1) hD.le))
  have hr : (z:ℝ)-X < ((i:ℝ)+1)*D := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  exact mem_biUnion hi ⟨z,⟨by linarith,by linarith⟩,hh⟩

def highSiteEvent (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ)
    (t s : Time) (w e : ℝ) (y : ℤ) :=
  {ω | (s:ℝ)*v w+e < lineScore (N ω) (M ω) y (spanWindow t s) .output w}

lemma single_strip_jar (hJ : 0 ≤ J) (hB : 0 ≤ B) (he : 0 < e) (X : ℝ)
    (hu : ∀ z, P.real (highSiteEvent N M v t s w e z)*p^2 ≤ B) :
    P.real (highStrip N M v t s w J e X)*p^2 ≤ (J+2)*B := by
  refine le_trans (weighted_cover (Finset.Icc ⌊X⌋ ⌊X+J⌋) (highSiteEvent N M v t s w e)
    ?_ (fun i _ => hu i)) (mul_le_mul_of_nonneg_right (strip_sites hJ X) hB)
  rintro ω ⟨z,hz,hh⟩
  have h : z ∈ Finset.Icc ⌊X⌋ ⌊X+J⌋ :=
    Finset.mem_Icc.mpr ⟨by simpa only [Int.floor_intCast] using Int.floor_mono hz.1,
      Int.le_floor.mpr hz.2⟩
  refine mem_biUnion h ?_
  change (s:ℝ)*v w+e < lineScore (N ω) (M ω) z (spanWindow t s) .output w
  linarith only [hh,he]

lemma tail_at_site_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (t s : Time) (w e : ℝ) (z : ℤ) :
    P.real (highSiteEvent N M (velocity P N M) t s w e z) ≤
      P.real {ω | e < |markError P N M 0 s w z ω|} := by
  let v := velocity P N M
  have hm : MeasurableSet {x : ℝ | e < |x - (s:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun x : ℝ => |x - (s:ℝ)*v w|) by fun_prop)
  have h := congrArg ENNReal.toReal ((Track.later_law hc t s z w).measure_mem_eq hm)
  simp only [markError,zero_add]
  refine (measureReal_mono ?_).trans_eq h
  intro ω hω
  have hh : (s:ℝ)*v w+e < lineScore (N ω) (M ω) z (spanWindow t s) .output w := hω
  change e < |laterValue (N ω) (M ω) t s z w - (s:ℝ)*v w|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  simp only [laterValue,laterScores,move_initial,scores]
  linarith only [hh]

end TetrominoDeposition.Sh.Link.MarkRanges
