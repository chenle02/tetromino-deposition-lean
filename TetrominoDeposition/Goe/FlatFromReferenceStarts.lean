/- Flat data at the origin. Localize a winning route by comparison with the vertical route. -/
module

public import TetrominoDeposition.Goe.StationaryBStarts
public import TetrominoDeposition.Cell.FlatScore

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer
open Graphical Cell StationaryB

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Bits}
  {α : unitInterval} {v : ℝ → ℝ} {H : T → Heights} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- The second component supplies the physical clocks after time zero. -/
def sample (w : T × T) : Sample T := (w, fun _ => 0)

def readout (H : T → Heights) (c n : ℝ) (w : T × T) : ℝ :=
  ((H w.2 0 n.toNNReal : ℝ) - c*n) / n ^ (1/3:ℝ)

def Local (N : T → Counts) (A : T → Bits) (H : T → Heights)
    (c n R : ℝ) (w : T × T) : Prop :=
  good (N w.2) ∧ readout H c n w = level N A c n 1 (sample w) 0 ∧
    Inside N A n 1 R (sample w) 0

omit [MeasurableSpace T] in
/-- For n ≥ 1 and a start farther than one scaled unit, the displacement
cost is at least the absolute displacement. A winner pays at most 2L. -/
private lemma inside {s b L R c : ℝ} {w : T × T} (hs : 1 ≤ s)
    (hg : good (N w.2)) (hb : 0 < b) (hR : max 1 (2*L/b) ≤ R)
    (hu : UpperBounds (wholeAxis N A w) c s 0 1 1 0 0 L b)
    (hl : LowerBounds (wholeAxis N A w) c s 0 1 1 0 0 L) :
    Inside N A s 1 R (sample w) 0 := by
  have hm := raw_max (p := sample w) (N := N) (A := A) (zero_lt_one.trans_le hs) one_pos hg 0
  obtain ⟨i, r, hr, he⟩ := hm.1
  refine ⟨i, ?_, r, hr, he⟩
  have low := hl 0 1 le_rfl (by simp) (by simp) 0 (by simp)
  have up := hu 0 1 le_rfl (by simp) (by simp) i 0 (min_le_of_right_le (by simp)) r hr
  have hw := hm.2 ⟨0, _, low.1.1, rfl⟩
  rw [he] at hw
  simp only [sample, zero_add] at hw
  by_contra! h
  have h1 : 1 ≤ |site s i| := (le_max_left _ _).trans (hR.trans h.le)
  have hs' : 1 ≤ s ^ (1/3:ℝ) := Real.one_le_rpow hs (by norm_num)
  have cost : |site s i| ≤ farCost s (-(site s i)) := by
    rw [farCost, abs_neg, sq]
    exact le_min (le_mul_of_one_le_left (abs_nonneg _) h1)
      (le_mul_of_one_le_left (abs_nonneg _) hs')
  have lower := low.2
  rw [rescaledReward] at lower
  have hle := div_le_div_of_nonneg_right (sub_le_sub_right hw (c*s*(1-0)))
    (by positivity : 0 ≤ s ^ (1/3:ℝ))
  simp only [Int.cast_zero, zero_div, zero_sub] at up
  have hc := mul_le_mul_of_nonneg_left cost hb.le
  have hc' := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt (hR.trans_lt h))
  unfold site at hc hc'
  linarith

/-- The radius is chosen independently of n. The equality of the observed and
variational solutions holds on a single full event for all real ages. -/
lemma localized (lattice : LatticeTarget.{0})
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hh : FlatSolution μ N A H) (hn : Tendsto n atTop atTop) {δ : ℝ} (hd : 0 < δ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop, Often (μ.prod μ) δ (Local N A H (v 0) (n m) R) := by
  obtain ⟨b,C,n₀,k,hb,_,_,_,hl⟩ := lattice α ha v hv T μ N A hm 1 1 0 one_pos le_rfl le_rfl
  have ht : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_le_const hd)).exists
  let L := C * (1+u)^k
  refine ⟨max 1 (2*L/b), fun R hR => ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop n₀),
    hn.eventually (eventually_ge_atTop 1)] with m h0 h1
  have lat : Often (μ.prod μ) δ (fun w =>
      UpperBounds (wholeAxis N A w) (v 0) (n m) 0 1 1 0 0 L b ∧
      LowerBounds (wholeAxis N A w) (v 0) (n m) 0 1 1 0 0 L) :=
    (hl (n m) h0 0 0 u hu).trans he
  obtain ⟨U,hU⟩ := reader_exists
  have clock : Often (μ.prod μ) 0 (fun w => good (N w.2) ∧ H w.2 = flat U (N w.2) (A w.2)) := by
    apply Often.of_ae
    have e : ∀ᵐ w ∂μ, good (N w) ∧ H w = flat U (N w) (A w) := by
      filter_upwards [search_event hm.1, trajectory_eq hU hm hh] with w h he using ⟨h.1, he⟩
    exact Measure.quasiMeasurePreserving_snd.ae e
  have both := clock.and lat
  rw [zero_add] at both
  refine both.mono ?_
  rintro w ⟨⟨hg,heq⟩,hu,hl⟩
  refine ⟨hg, ?_, inside h1 hg hb hR hu hl⟩
  simp only [readout, heq, zero_real_flat hg hU, level, raw, sample, Endgame.height,
    mul_one, sub_zero]

end FlatTransfer
end TetrominoDeposition.Goe
