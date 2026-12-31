/-
Le Chen. P:sh-chord A2, Chapter 20, first tracking phase. Apply the supplied envelope to the
four tilts on a fresh interval. Adapted from Cell/PieceDeviation, SelectedTests,
TrackingCostClosure and TiltDeviationCost.
-/
module

public import TetrominoDeposition.Sh.Track.Width
public import TetrominoDeposition.Sh.Track.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Track

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m : ℝ}

def excess (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (v : ℝ → ℝ) (l : Time) (y : ℤ) (h p : ℝ) :=
  {ω | share*h < |laterValue (N ω) (M ω) (remainingPart l) (takenPart l) y (m+p) -
    share*l*v p|}

lemma excess_law [IsProbabilityMeasure μ] (m : ℝ) (hc : Inputs μ P N M) (l : Time) (y : ℤ) (h p : ℝ) :
    let v := centred (velocity P N M) m
    P.real (excess N M m v l y h p) =
      P.real {ω | share*h < |markError P N M m (takenPart l) p y ω|} := by
  intro v
  have hm : MeasurableSet {z : ℝ | share*h < |z - (takenPart l:ℝ)*v p|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (takenPart l:ℝ)*v p|) by fun_prop)
  have he := (later_law hc (remainingPart l) (takenPart l) y (m+p)).measure_mem_eq hm
  simpa only [measureReal_def,excess,markError,centred,preimage,mem_ofPred_eq,taken_real,v,comp_apply] using
    congrArg ENNReal.toReal he

lemma excess_le [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hk : H.K ∈ markUsable P N M m H a q)
    (hl : 1000 ≤ (l:ℝ)) (hp : |p| < a)
    (hh : 0 < h) (y : ℤ) :
    let v := centred (velocity P N M) m
    P.real (excess N M m v l y h p) ≤
      (envelope H v a p (share*l) (share*h)/(share*h))^q := by
  intro v
  rw [excess_law m hc]
  have hb := hk.2 (takenPart l) (taken_long hl) p hp y _ (mul_pos share_pos hh)
  rw [taken_real] at hb
  exact hb

open scoped Classical

def bad (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (v : ℝ → ℝ) (l : Time)
    (a X h w : ℝ) (y : ℤ) :=
  ⋃ p ∈ pieceTilts v a l X h w, excess N M m v l y h p

omit [MeasurableSpace Ω] in
lemma bracket (v : ℝ → ℝ) (l : Time) (a X h w : ℝ) (y : ℤ)
    {ω : Ω} (hω : ω ∉ bad N M m v l a X h w y)
    (hp : p ∈ pieceTilts v a l X h w) :
    let f := laterValue (N ω) (M ω) (remainingPart l) (takenPart l) y (m+p)
    share*l*v p-share*h ≤ f ∧ f ≤ share*l*v p+share*h := by
  have hn : ω ∉ excess N M m v l y h p :=
    fun h' => hω (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,h'⟩⟩)
  unfold excess at hn
  simp only [mem_ofPred_eq,not_lt,abs_le] at hn
  dsimp only
  constructor <;> linarith

lemma bad_le [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1)
    (hq : 8 ≤ q) (hk : H.K ∈ markUsable P N M m H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : 1000 ≤ (l:ℝ)) (hs : l ≤ s)
    (X : ℝ) (y : ℤ)
    (hm : tiltLoss (centred (velocity P N M) m) a l X w +
      56*pieceTolerance s e l ≤ E+56*e) :
    let v := centred (velocity P N M) m
    let h := pieceTolerance s e l
    let D := pieceBound H v a w s e E
    P.real (bad N M m v l a X h w y) ≤ 4*(D*((l:ℝ)/s)^(piecePower H))^q := by
  intro v h D
  have ha := (abs_nonneg w).trans_lt hw
  have hd : 0 < (l:ℝ) := by linarith
  have ht : (l:ℝ) ≤ s := hs
  have hu := hd.trans_le ht
  have hh : 0 < h := tolerance_pos he hd hu
  have hf : ConvexOn ℝ univ v := convex (speed_convex hc .output) m
  have hj := tolerance_le he hd ht
  have h₀ : 0 ≤ D := by
    have h₁ := envelope_nonneg hH hw hu v e
    unfold D pieceBound
    positivity
  have bound (p : ℝ) (h' : p ∈ pieceTilts v a l X h w) :
      P.real (excess N M m v l y h p) ≤ (D*((l:ℝ)/s)^(piecePower H))^q := by
    obtain ⟨hn,hi₀⟩ := test_band hf hw hd hh hj hE hm (test_location hf ha hd hh h')
    have hi := test_interior hw hh he hE hn
    have hw' := cost_width hf hw hi hd ht hh he hE hi₀
    have hb := piece_expense hH hr hw hi hd ht he hE hn hw'
    have hi' := envelope_nonneg hH hi (mul_pos share_pos hd) v (share*h)
    exact (excess_le hc hk hl hi hh y).trans
      (Real.rpow_le_rpow (div_nonneg hi' (mul_pos share_pos hh).le) hb (by linarith))
  unfold bad
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum bound).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast test_count v a l X h w) (by positivity)

end TetrominoDeposition.Sh.Link.Track
