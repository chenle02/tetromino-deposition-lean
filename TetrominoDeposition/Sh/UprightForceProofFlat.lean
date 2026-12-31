/-
Le Chen. T:sh-order, I10f. One event for every start in a narrow bin. Book, Chapters 16
and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofPoint
public import TetrominoDeposition.Cell.ShortfallSupplyMoment
public import TetrominoDeposition.Cell.ShortfallInterval
public import TetrominoDeposition.Shells.Repeat.Small

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Cell.Shortfall

lemma round_window {z w d : ℝ} (h : 1 ≤ d/2*w) {i : ℤ}
    (hi : i ∈ siteWindow z (d/2*w)) : near ⌊d*w⌋₊ ⌊z⌋ i := by
  change |(i:ℝ)-z| ≤ d/2*w at hi
  have h' : |((i-⌊z⌋:ℤ):ℝ)| ≤ d*w := by
    rw [Int.cast_sub,abs_le]
    constructor <;> linarith [abs_le.mp hi,Int.floor_le z,Int.lt_floor_add_one z]
  have hh : ((i-⌊z⌋).natAbs : ℝ) ≤ d*w := by simpa using h'
  have hn := Nat.le_floor hh
  unfold near
  omega

/-- The point comparison uses book units. The oscillation supplied
by the physical heights is four times the corresponding oscillation
of the field. -/
lemma flat_window {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    (hf : FlatMoments.{u}) {c p t₀ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hpt : PointBound.{u} S (g 0) c p t₀) :
    ∃ δ t₁ : ℝ, 0 < δ ∧ t₀ ≤ t₁ ∧ S.t₀ ≤ t₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, t₁ ≤ (t:ℝ) → ∀ z : ℝ,
          p/2 ≤ P.real {ω | ∀ i ∈ siteWindow z (δ*S.W t),
            c*S.B t/2 < (t:ℝ)*g 0 - field N t 0 i ω} := by
  obtain ⟨K,hK⟩ := Ratios.spatial hf
  obtain ⟨C,hC,hOsc⟩ := (Cell.spatialOscillation.{u}).1 K 4 (by norm_num)
  obtain ⟨d,hd,hsize⟩ := choose_size (half_pos hp) (show 0 < 2*c by positivity) hC
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((Shells.Repeat.height_atTop hs).eventually_ge_atTop 1).and
      ((Shells.Repeat.height_atTop hs).eventually_ge_atTop (2/d)))
  refine ⟨d/2,max (max t₀ S.t₀) T,half_pos hd,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hn t ht z
  obtain ⟨h₁,h₂⟩ := hT t ((le_max_right _ _).trans ht)
  have ht' := (le_max_left _ _).trans ht
  have htt := hs.t₀_ge.trans ((le_max_right _ _).trans ht')
  have hb := hs.pos t (zero_lt_one.trans_le htt)
  have hw : 1 ≤ d/2 * (S.B t)^2 := by
    have h := (div_le_iff₀ hd).mp h₂
    nlinarith [mul_le_mul_of_nonneg_right (show S.B t ≤ (S.B t)^2 by nlinarith) hd.le]
  let n := ⌊d*(S.B t)^2⌋₊
  let y := ⌊z⌋
  have hn' : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  obtain ⟨hi,hu⟩ := Cell.ShortfallSupply.fourth (hOsc Ω P _ (hK Ω P _ hn t htt) n hn' y)
  let U := fun ω => Cell.shortOsc n y (fun i => Cell.scoreFromZero N (fun _ => M) .output 0 i t ω)
  have hbad := fluctuation (U := U) hb (show 0 < 2*c by positivity) hC hsize
    (Nat.floor_le (show 0 ≤ d*(S.B t)^2 by positivity)) hi hu
  let F := {ω | 2*c*S.B t < U ω}
  let E := {ω | ∀ i ∈ siteWindow z (d/2*S.W t), c*S.B t/2 < (t:ℝ)*g 0 - field N t 0 i ω}
  have hpr : p ≤ P.real (E ∪ F) := by
    refine (point_at hpt hn ((le_max_left _ _).trans ht') y).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [ae_all_iff.mpr (Ratios.four hn t)] with ω hω h
    refine or_iff_not_imp_right.mpr fun hF i hi' => ?_
    have hU : U ω ≤ 2*c*S.B t := le_of_not_gt hF
    have hosc := (oscillation_le (fun j => Cell.scoreFromZero N (fun _ => M) .output 0 j t ω)
      (round_window hw hi')).trans hU
    rw [hω i,hω y] at hosc
    change c*S.B t < (t:ℝ)*g 0 - field N t 0 y ω at h
    linarith
  change P.real F ≤ p/2 at hbad
  change p/2 ≤ P.real E
  linarith [measureReal_union_le (μ := P) E F]

end TetrominoDeposition.Sh.Upright.Forcing
