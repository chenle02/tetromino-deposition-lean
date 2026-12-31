/-
Le Chen. P:sh-chord. Expected junction error for a translated tilt interval. Book, Chapters
14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Tests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Split

open Graphical Cell Cell.Chord

open Cell.Junction (first tests tests_card exists_split last_score)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {M : Ω → Marks}
  {h : TailParameters} {T d : Time} {a u o ν q R A w : ℝ}

lemma error (hm : Inputs μ P N M) (hh : h.Valid) (hq : 8 ≤ q)
    (ht : 1 ≤ (T:ℝ)) (hu : |u| < a) (hk : h.K ∈ markUsable P N M o h a q) :
    let X := markError P N M o T u 0
    let Y := heightScale h (centred (velocity P N M) o) a u T 1
    Integrable (fun ω => |X ω|) P ∧ (∫ ω, |X ω| ∂P) ≤ 13*Y := by
  intro X Y
  have hi : Integrable X P :=
    (lineScore_mean hm 0 (initialWindow T) .output (o+u)).1.sub (integrable_const _)
  have hv : ConvexOn ℝ univ (centred (velocity P N M) o) :=
    Track.convex (speed_convex hm .output) o
  have hh' := envelopeForJar.1 h hh _ hv a u T q ((abs_nonneg _).trans_lt hu)
    hu ht hq Ω P X hi.aemeasurable (hk.2 T ht u hu 0)
  obtain ⟨_,hj,hs⟩ := hh'.2 0 (.inl rfl)
  have hp : 0 < Y := zero_lt_one.trans_le
    (root_exists (Slope.envelope_controlled hh hv hu ht) (le_refl 1)).1
  simp only [sub_zero] at hj
  exact ⟨hi.abs,first hi hp hj (by simpa [X,Y,effectiveMass] using hs 1 le_rfl univ)⟩

def lastValue (N : Ω → Counts) (M : Ω → Marks) (d T : Time) (w : ℝ) (ω : Ω) :=
  lineScore (N ω) (M ω) 0 (moveWindow d (initialWindow T)) .output w

lemma last_law (hm : Inputs μ P N M) (d T : Time) (w : ℝ) :
    IdentDistrib (lastValue N M d T w) (scoreFromZero N M .output w 0 T) P P :=
  (field_split hm d).2.comp (observe_meas .output w T 0).fst

def lastError (N : Ω → Counts) (M : Ω → Marks) (o : ℝ) (g : ℝ → ℝ) (d T : Time)
    (w : ℝ) (ω : Ω) := |lastValue N M d T (o+w) ω - (T:ℝ)*g w|

lemma last_error (hm : Inputs μ P N M) (ho : RangeOrder h q R A)
    (ht : 1 ≤ (T:ℝ)) (hu : |u| < a) (hk : h.K ∈ markUsable P N M o h a q)
    (d : Time) :
    let g := centred (velocity P N M) o
    let S := heightScale h g a u T 1
    rangeSlope g a u T S R w →
      Integrable (lastError N M o g d T w) P ∧
      (∫ ω, lastError N M o g d T w ω ∂P) ≤ 208*S := by
  intro g S hw
  have hl := (last_law hm d T (o+w)).comp
    (show Measurable (fun x : ℝ => |x - (T:ℝ)*g w|) by fun_prop)
  obtain ⟨hi,he⟩ := error hm ho.valid (by linarith only [ho.moment] : 8 ≤ q) ht hw.1 hk
  refine ⟨hl.integrable_iff.mpr hi,hl.integral_eq.trans_le (he.trans ?_)⟩
  have hy := test_height (g:=g) ho (Track.convex (speed_convex hm .output) o) hu ht hw
  change 13*heightScale h g a w T 1 ≤ 208*heightScale h g a u T 1
  unfold g
  linarith only [hy]

def budget (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (o a u S : ℝ)
    (d T : Time) (ω : Ω) :=
  let g := centred (velocity P N M) o
  S/2 + |markError P N M o (d+T) u 0 ω| +
    ∑ w ∈ tests g a u T S, lastError N M o g d T w ω

lemma expected (hm : Inputs μ P N M) (ho : RangeOrder h q R A)
    (ht : 1 ≤ (T:ℝ)) (hd : d ≤ T) (hu : |u| < a) (hk : h.K ∈ markUsable P N M o h a q)
    (hn : supportedAt (centred (velocity P N M) o) u ν) :
    let S := heightScale h (centred (velocity P N M) o) a u T 1
    Integrable (budget P N M o a u S d T) P ∧
    (∫ ω, budget P N M o a u S d T ω ∂P) ≤ 651*S := by
  intro S
  let g := centred (velocity P N M) o
  let I := tests g a u T S
  let Y := lastError N M o g d T
  have hv : ConvexOn ℝ univ (centred (velocity P N M) o) :=
    Track.convex (speed_convex hm .output) o
  have hs : 0 < S := zero_lt_one.trans_le
    (root_exists (Slope.envelope_controlled ho.valid hv hu ht) (le_refl 1)).1
  have hw (w : ℝ) (hi : w ∈ I) : Integrable (Y w) P ∧ (∫ ω, Y w ω ∂P) ≤ 208*S :=
    last_error hm ho ht hu hk d (test_slopes hv hu (zero_lt_one.trans_le ht)
      hs ho.ratio hn hi)
  have hi (w : ℝ) (hw' : w ∈ I) := (hw w hw').1
  have hu' : (∫ ω, ∑ w ∈ I, Y w ω ∂P) ≤ 624*S := by
    rw [integral_finsetSum I hi]
    calc
      _ ≤ ∑ _w ∈ I, 208*S := Finset.sum_le_sum fun w hx => (hw w hx).2
      _ = (I.card:ℝ)*(208*S) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 3*(208*S) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast tests_card g a u T S) (by positivity)
      _ = _ := by ring
  have ht' : (T:ℝ) ≤ ((d+T:Time):ℝ) := by simp
  have hd' : ((d+T:Time):ℝ) ≤ 2*(T:ℝ) := by
    rw [NNReal.coe_add,two_mul]
    exact add_le_add_left (show (d:ℝ) ≤ T from hd) _
  have hy := whole_height ho.valid hv hu ht ht' hd'
  obtain ⟨hj,hb⟩ := error hm ho.valid (by linarith only [ho.moment] : 8 ≤ q) (ht.trans ht') hu hk
  have hc := integrable_const (μ:=P) (S/2)
  have hz : Integrable (fun ω => S/2 + |markError P N M o (d+T) u 0 ω|) P := hc.add hj
  have hf : Integrable (fun ω => ∑ w ∈ I, Y w ω) P := integrable_finsetSum _ hi
  refine ⟨hz.add hf,?_⟩
  unfold budget
  dsimp only
  rw [integral_add hz hf,integral_add hc hj,integral_const,probReal_univ,one_smul]
  unfold S at *
  linarith only [hs,hy,hb,hu']

end TetrominoDeposition.Sh.Link.Centring.Split
