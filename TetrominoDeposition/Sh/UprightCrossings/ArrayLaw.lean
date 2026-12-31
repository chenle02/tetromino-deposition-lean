/-
Le Chen. T:sh-order, I13e–g. D1. Independent seeds by box, joint domination across
systems. Book, Chapter 20. Adapts Sh.AnchorCrossings.ArrayLaw.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.OneBox
public import TetrominoDeposition.Sh.UprightCrossings.ComposeLaw
public import TetrominoDeposition.Sh.UprightCrossings.Allowance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V}
  {μ : Measure AxisZ} {M c δ : ℝ}

def price (b : Budget) (M : ℝ) :=
  max 1 (max (Real.exp (M*(b.H false)^2)) (Real.exp (M*(b.H true)^2)))

def priceCap (d D : ℝ) (K : ℕ) (b : Budget) (M : ℝ) :=
  price b M ^ maxBoxes D d K

def prices (p : Panels) (M : ℝ) := priceCap p.d p.D p.K p.b M

lemma cap_one (d D : ℝ) (K : ℕ) (b : Budget) (M : ℝ) : 1 ≤ priceCap d D K b M :=
  one_le_pow₀ (le_max_left _ _)

lemma apart_list {F : Finset p.Idx} (h : F ∈ p.choices) :
    F.toList.Pairwise (fun i j => (p.region i).apart (p.region j)) := by
  apply List.Pairwise.imp_of_mem _ F.nodup_toList
  intro i j hi hj hn
  exact (mem_choices.mp h).1 i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hn

abbrev Trials (p : Panels) (μ : Measure AxisZ) (M : ℝ) (ν : Measure V) :=
  ∀ b : p.Idx, p.BoxTrial μ M ν b

namespace Trials

variable (w : p.Trials μ M ν)

def run := fun b => (w b).f
def pts := fun b => (w b).pts

lemma ch (b : p.Idx) : Change (p.region b) (pts w b) (run w b) :=
  Compose.one_change (w b).ch

lemma mark (b : p.Idx) : ∀ X x u, u ∈ pts w b X x → u.2.2 = true :=
  Compose.one_marked (w b).ch (w b).mark

lemma density_le (p : Panels) (M : ℝ) (b : p.Idx) : p.density M b ≤ price p.b M := by
  unfold density price
  apply le_trans _ (le_max_right _ _)
  cases b.2.2
  · exact le_max_left _ _
  · exact le_max_right _ _

variable [Fintype ι] [IsProbabilityMeasure ν]

lemma sequential (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core) (F : Finset p.Idx) :
    (∀ᵐ v ∂Θ.prod (Measure.pi fun _ : p.Idx => ν), ∀ i,
      Compose.Good (pts w) (run w) F.toList (v.1 i) v.2) ∧
    (Θ.prod (Measure.pi fun _ : p.Idx => ν)).map (fun v i =>
      Compose.run (run w) F.toList (v.1 i) v.2) ≤
        ENNReal.ofReal (price p.b M)^F.toList.length • Θ := by
  refine Compose.law (ch w) (fun b => ?_) (fun b => ?_) F.nodup_toList
  · refine ((w b).law ι hι Θ hΘ).2.trans ?_
    exact fun E => mul_le_mul_left (ENNReal.ofReal_le_ofReal (density_le p M b)) _
  · filter_upwards [((w b).law ι hι Θ hΘ).1] with v hv i
    change Adds (Compose.onePoints _ _ _ _) _ _
    rw [Compose.one_points_of_adds (w b).ch (hv i).1]
    exact (hv i).1

lemma passes (fit : p.Fit c M δ) (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core) :
    p.Cover Θ (Measure.pi fun _ : p.Idx => ν) 0 (fun X x =>
      ∀ F ∈ p.choices, ∀ i, Compose.Pass (run w) F.toList (X i) x) := by
  refine Cover.sure ?_ ?_ ?_
  · let U := (ι → Clock) × (p.Idx → V)
    have he : {v : U | ∀ F ∈ p.choices, ∀ i, Compose.Pass (run w) F.toList (v.1 i) v.2} =
        ⋂ F ∈ p.choices, ⋂ i, {v : U | Compose.Pass (run w) F.toList (v.1 i) v.2} := by
      ext v; simp
    rw [he]
    refine p.choices.measurableSet_biInter fun F _ => .iInter fun i => ?_
    have hm : Measurable (fun v : (ι → Clock) × (p.Idx → V) => (v.1 i,v.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hm (Compose.pass_meas (fun b => (ch w b).meas) F.toList)
  · intro X Y h x
    exact forall_congr' fun F => forall_congr' fun _ => forall_congr' fun i =>
      Compose.pass_local (ch w) fit.region_sub F.toList (h i) x
  · filter_upwards [ae_all_iff.mpr fun F => (sequential w hι hΘ F).1] with v hv F hF i
    exact Compose.pass_of_good (ch w) (apart_list hF) (hv F i)

lemma joint (fit : p.Fit c M δ) (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core)
    {F : Finset p.Idx} (hF : F ∈ p.choices) :
    (∀ᵐ v ∂Θ.prod (Measure.pi fun _ : p.Idx => ν), ∀ i,
      Adds (Compose.points p.core (run w) F.toList (v.1 i) v.2) (v.1 i)
        (Compose.act p.core (run w) F.toList (v.1 i) v.2)) ∧
    (Θ.prod (Measure.pi fun _ : p.Idx => ν)).map (fun v i =>
      Compose.act p.core (run w) F.toList (v.1 i) v.2) ≤ ENNReal.ofReal (p.prices M) • Θ := by
  obtain ⟨ha,hd⟩ := sequential w hι hΘ F
  constructor
  · filter_upwards [ha] with v hv i
    exact (Compose.of_good (ch w) fit.region_sub (apart_list hF) (hv i)).2.2
  · refine le_trans (le_of_eq (Measure.map_congr ?_)) (hd.trans ?_)
    · filter_upwards [ha] with v hv
      exact funext fun i => (Compose.of_good (ch w) fit.region_sub (apart_list hF) (hv i)).2.1
    · have hp : 1 ≤ price p.b M := le_max_left _ _
      have hs : F.toList.length ≤ maxBoxes p.D p.d p.K := by
        rw [Finset.length_toList]
        exact (Finset.card_le_univ F).trans fit.card
      unfold prices priceCap
      rw [ENNReal.ofReal_pow (zero_le_one.trans hp)]
      have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (price p.b M) := by
        simpa using ENNReal.ofReal_le_ofReal hp
      exact fun E => mul_le_mul_left (pow_le_pow_right₀ hp' hs) _

end Trials

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
