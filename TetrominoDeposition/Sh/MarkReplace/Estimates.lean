/-
Le Chen. P:sh-chord A3, Chapter 20. Apply the cost bounds with C independent of all the scales
and the coupling. Adapted from Cell/IntervalData, ResampleEstimate and TranslateEstimate.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Bands
public import TetrominoDeposition.Sh.MarkReplace.Coupling
public import TetrominoDeposition.Sh.MarkReplace.Projection
public import TetrominoDeposition.Sh.MarkReplace.Gap
public import TetrominoDeposition.Cell.MoveDurations

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (TailParameters RangeOrder heightScale widthScale gridTime grid_duration tp_pos clipRecord recordScore slideRecord
  within_score absorb_period move_times translate_cost_bound)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

structure IntervalData (ρ : Measure Film) (H : TailParameters) (v : ℝ → ℝ)
    (o a w X R A r q C : ℝ) (T : Time) : Prop where
  ord : RangeOrder H q R A
  big : 2 ≤ A
  delta : H.δ ≤ 1/10000
  slope : |w| < a
  level : 1 ≤ r
  cvx : ConvexOn ℝ univ v
  atTime : (T:ℝ) = X
  positive : 1 ≤ X
  constant : 1 ≤ C
  grids : gridsHold ρ T v o a w R C A (R^(-(12000:ℝ))*r^(-q))
    (fun s => heightScale H v a w s r) (fun s => widthScale H v a w s r)
  bands : bandsHold ρ T v o w R (widthScale H v a w T r) C A (R^(-(12000:ℝ))*r^(-q))
    (fun s => heightScale H v a w s r)
  frame : ∀ s : Time, (s:ℝ) ∈ Icc (X/R) (2*X) →
    MarkRanges.WindowData H v a w X R A r q s (widthScale H v a w X r) (heightScale H v a w s r)
  fresh : ∀ s : Time, (s:ℝ) ∈ Icc (X/R) (2*X) → ∀ E, 0 ≤ E → E ≤ R^4*heightScale H v a w s r →
    uniformLinks ρ s v o a w E (A*heightScale H v a w s r) (R^(-(12000:ℝ))*r^(-q))

lemma resample_estimate (hc : Inputs μ ρ frames labels)
    (hd : IntervalData ρ H v o a w X R A r q C T)
    (hs : (T:ℝ)/R ≤ (s:ℝ)) (hi : i < j) (hj : (j:Time)*s = T)
    {U V : Ω → Catalogue} {J K : Ω → Film}
    (hJ : MeasurePreserving J P ρ) (hK : MeasurePreserving K P ρ)
    (hJ' : ∀ᵐ ω ∂P, tape (J ω) = U ω) (hK' : ∀ᵐ ω ∂P, tape (K ω) = V ω)
    (he : ∀ᵐ ω ∂P, clipRecord 0 (gridTime s i) (U ω) = clipRecord 0 (gridTime s i) (V ω) ∧
      clipRecord (gridTime s i+s) (T-(gridTime s i+s)) (U ω) =
        clipRecord (gridTime s i+s) (T-(gridTime s i+s)) (V ω)) :
    P.real {ω | (2*C+110)*A*heightScale H v a w s r <
      |recordScore T (o+w) (U ω)-recordScore T (o+w) (V ω)|} ≤ R^(-(11000:ℝ))*r^(-q) := by
  obtain ⟨h₁,h₂⟩ := grid_duration hi hj
  have h₃ : (s:ℝ) ∈ Icc ((T:ℝ)/R) (2*(T:ℝ)) :=
    ⟨hs,by linarith [NNReal.coe_le_coe.mpr h₁,T.coe_nonneg]⟩
  have ht := add_tsub_cancel_of_le h₂
  have hp := cost_choice hc hd.grids h₃ hi rfl hj ht
  rw [hd.atTime] at h₃
  have hf := hd.frame s h₃
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le hd.ord.big
  have hR := zero_lt_one.trans_le hd.ord.period
  have hr := zero_lt_one.trans_le hd.level
  have hu := hd.fresh s h₃ _ (by positivity) le_rfl
  have hb := refresh_bound hc ht hu (by positivity) hp
  have hj' := lift_coupling hc ht hb hJ hK hJ' hK' he
  rw [← within_score]
  refine (hj'.relax (absorb_period hd.ord.ratio (by positivity)
    (by norm_num) (by norm_num))).mp ?_
  exact Eventually.of_forall fun ω hω =>
    le_trans hω (by linarith only [mul_pos hA hh])

lemma translate_estimate (hc : Inputs μ ρ frames labels)
    (hd : IntervalData ρ H v o a w X R A r q C T)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hf : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (ht : t+s ≤ T) (hu : (T:ℝ)/R ≤ (u:ℝ)) (hU : (u:ℝ)*A^2000 ≤ (T:ℝ))
    (he : (d:ℝ) = (u:ℝ)*A^800) (hk : |(k:ℝ)| ≤ A^300*(⌈widthScale H v a w u r⌉₊:ℝ)) :
    let F := recordScore T (o+w) ∘ D
    let G := recordScore T (o+w) ∘ slideRecord t s k ∘ D
    let Q := P.prod (P.prod P)
    IdentDistrib G F P P ∧
      ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
        Q.real {ω | F' ω+(2*C+110)*A*heightScale H v a w d r <
          max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*r^(-q) := by
  obtain ⟨h₁,h₂,h₃⟩ := move_times hd.big hu hU he
  rw [hd.atTime] at h₁ h₂
  have hb := hd.frame u h₁
  have hg := hd.frame d h₂
  have ho := hd.ord
  have hh := (tp_pos hg.time _).trans_le hg.height
  have hr := zero_lt_one.trans_le hd.level
  have hR := zero_lt_one.trans_le ho.period
  have hw := gap_room_convex hd.cvx ho.valid hd.slope hd.level hd.big hb.duration he
    hd.delta hb.widthLo
  obtain ⟨m,h₀,h₄,h₅⟩ := gap_integer_convex hd.cvx hd.slope hg.duration hh hw hk
  have h₆ := hd.fresh d h₂ _ hh.le (le_mul_of_one_le_left hh.le (one_le_pow₀ ho.period))
  have hz : 1 ≤ widthScale H v a w T r := hd.atTime.symm ▸ hg.bigD
  have h₇ := cost_trim hc hd.grids hd.bands ho.ratio hz h₃
  have h₈ := compare_extension hc (add_tsub_cancel_of_le ht) h₆ (by positivity) h₀ h₄ h₅ h₇
  have h₉ := double_scale_convex hd.cvx ho.valid hd.slope hd.level hg.duration
  rw [← NNReal.coe_add] at h₉
  have hu' := translate_cost_bound hd.constant ho.big hh h₉
  apply lift_translation (m:=m) hc hj hf
  refine (h₈.relax (absorb_period ho.ratio (by positivity) (by norm_num) (by norm_num))).mp ?_
  exact Eventually.of_forall fun _ h => le_trans h (add_le_add_right hu' _)

end TetrominoDeposition.Sh.Link.MarkReplace
