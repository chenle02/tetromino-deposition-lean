/-
Le Chen. P:sh-chord. A single error for all optimizing splits of each marked record. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.SplitMean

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
  {μ : Measure Mark} {N : Ω → Counts} {M : Ω → Marks} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u o ν p q R A S W w L : ℝ}

omit [IsProbabilityMeasure P] in
lemma point (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (ω : Ω) (ho : good (N ω)) (hd : exactDepth (N ω))
    (hv : ConvexOn ℝ univ (centred (velocity P N M) o))
    (hu : |u| < a) (ht : 0 < (T:ℝ)) (hs : 0 < S)
    (hn : supportedAt (centred (velocity P N M) o) u ν)
    (hw : optimalSplit (N ω) (M ω) (o+u) d T x p) :
    let g := centred (velocity P N M) o
    let F := scoreFromZero N M .output (o+u)
    p ≤ lastValue N M d T (o+u) ω ∧
    S/2*(|(x:ℝ)-ν*T|/width g a T u S) ≤ budget P N M o a u S d T ω + F x d ω - (d:ℝ)*g u := by
  intro g F
  refine ⟨by simpa only [lastValue,sub_self,zero_mul,add_zero] using last_score ho hd hw.1 (o+u),?_⟩
  let E := ∑ w ∈ tests g a u T S, lastError N M o g d T w ω
  have hl (w : ℝ) (hi : w ∈ tests g a u T S) :
      tiltGain g u w T x ≤ E+(T:ℝ)*g u-p := by
    have hy : lastValue N M d T (o+w) ω - (T:ℝ)*g w ≤ E :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f:=fun z => lastError N M o g d T z ω) (fun _ _ => abs_nonneg _) hi)
    have hz : p+(w-u)*(x:ℝ) ≤ lastValue N M d T (o+w) ω := by
      simpa only [lastValue,add_sub_add_left_eq_sub] using last_score ho hd hw.1 (o+w)
    unfold tiltGain
    linarith only [hy,hz]
  have hr := distance hv hu ht hs hn hl
  have hf : F 0 (d+T) ω = F x d ω + p := hw.2
  have hb : -(F 0 (d+T) ω - ((d:ℝ)+(T:ℝ))*g u) ≤ |markError P N M o (d+T) u 0 ω| := by
    rw [← NNReal.coe_add]
    exact neg_le_abs _
  change _ ≤ S/2 + |markError P N M o (d+T) u 0 ω| + E + F x d ω - (d:ℝ)*g u
  linarith only [hf,hb,hr]

/-- The same integrable error works simultaneously for all maximizing
splits. For the book take d = T - η T. -/
theorem junction.{v} :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Marks), Inputs μ P N M →
        ∀ o : ℝ, let g := centred (velocity P N M) o
        ∀ a K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ markUsable P N M o h a (momentOrder H) →
          ∀ u ν : ℝ, |u| < a → (∀ w, g u + ν*(w-u) ≤ g w) →
            ∀ T d : Time, 1 ≤ (T:ℝ) → d ≤ T →
              let S := heightScale h g a u T 1
              let W := widthScale h g a u T 1
              let F := scoreFromZero N M .output (o+u)
              let G := fun ω => lineScore (N ω) (M ω) 0
                (moveWindow d (initialWindow T)) .output (o+u)
              IdentDistrib G (F 0 T) P P ∧ Integrable G P ∧
              ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) ≤ C*S ∧
                ∀ᵐ ω ∂P, 0 ≤ U ω ∧
                  (∃ x p, optimalSplit (N ω) (M ω) (o+u) d T x p) ∧
                  ∀ x p, optimalSplit (N ω) (M ω) (o+u) d T x p →
                    p ≤ G ω ∧
                    S/2 * (|(x:ℝ)-ν*T|/W) ≤ U ω + F x d ω - (d:ℝ)*g u := by
  refine ⟨651,by norm_num,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high] with H hH
  intro μ _ Ω _ P _ N M hm o g a K ζ hK hz hz' h hk u ν hu hn T d ht hd S W F G
  have ho := range_order hH hK hz hz'
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hm .output) o
  have hh := last_law hm d T (o+u)
  have hi := hh.integrable_iff.mpr (lineScore_mean hm 0 (initialWindow T) .output (o+u)).1
  have hs : 0 < S := zero_lt_one.trans_le
    (root_exists (Slope.envelope_controlled ho.valid hv hu ht) (le_refl 1)).1
  obtain ⟨hj,hb⟩ := expected hm ho ht hd hu hk hn
  refine ⟨hh,hi,budget P N M o a u S d T,hj,hb,?_⟩
  filter_upwards [search_event hm.1] with ω hω
  refine ⟨?_,exists_split hω.1 hω.2 _ _ _ _,fun _ _ hw =>
    point P N M ω hω.1 hω.2 hv hu (zero_lt_one.trans_le ht) hs hn hw⟩
  exact add_nonneg (add_nonneg (by positivity) (abs_nonneg _))
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

end TetrominoDeposition.Sh.Link.Centring.Split
