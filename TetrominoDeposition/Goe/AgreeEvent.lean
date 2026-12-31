/-
Le Chen. T:goe-flat, step 3: the confinement of the optimal paths as one event that
can be read from the clocks. Its probability, and the law of the rewards, are the same in
every environment of marked clocks, in particular in the glued one. Book, Chapter 18,
L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.AgreeConfine
public import TetrominoDeposition.Goe.AgreeGlue
public import TetrominoDeposition.Goe.CandidateSymmetry
public import TetrominoDeposition.Goe.CompactScale
public import TetrominoDeposition.Shells.GainLinks
import TetrominoDeposition.Goe.CompactSlab
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Diameter (Visible)
open Shells.GainLinks (Links links_read)
open Graphical (Counts)

variable {X Y : AxisZ} {i j : ℤ}

/-! ### The event -/

/-- Some path from j to i inside J over the slab [-T,0] has the greatest reward r among all
paths with these ends. -/
def Held (T : ℝ) (J : Set ℤ) (i j : ℤ) (X : AxisZ) : Prop :=
  ∃ r : ℤ, Links (-T) T 0 (-r) {j} {i} J X ∧ ¬ Links (-T) T 0 (-(r + 1)) {j} {i} univ X

lemma slab_end (T : ℝ) : before (-T + T) = before (-(0 : ℝ)) := by
  rw [neg_add_cancel, neg_zero]

lemma links_iff {T r : ℝ} {J : Set ℤ} : Links (-T) T 0 (-r) {j} {i} J X ↔
    ∃ p, Endpoints X none (before (-T)) (before (-(0 : ℝ))) j i p ∧ p.Confined none J ∧
      r ≤ p.reward := by
  constructor
  · intro h
    obtain ⟨p, ⟨h1, h2⟩, h3, h4, h5⟩ := h j rfl i rfl
    rw [slab_end] at h1
    have e : Endpoints X none (before (-T)) (before (-(0 : ℝ))) j i p := ⟨h1, h3, h4⟩
    refine ⟨p, e, h2, ?_⟩
    rw [cost_of_ends e] at h5
    linarith
  · rintro ⟨p, h1, h2, h3⟩ _ rfl _ rfl
    refine ⟨p, ⟨by rw [slab_end]; exact h1.1, h2⟩, h1.2.1, h1.2.2, ?_⟩
    rw [cost_of_ends h1]
    linarith

lemma held_iff {T : ℝ} {J : Set ℤ} (c : ℝ) :
    Held T J i j X ↔ ∃ p, Optimal X c 0 T i j p ∧ p.Confined none J := by
  constructor
  · rintro ⟨r, h1, h2⟩
    obtain ⟨p, hp, hc, hr⟩ := links_iff.1 h1
    refine ⟨p, ⟨hp, fun q hq => ?_⟩, hc⟩
    rw [cost_of_ends hp, cost_of_ends hq]
    have h3 : ¬ ((r : ℝ) + 1 ≤ q.reward) := fun h =>
      h2 (links_iff.2 ⟨q, hq, fun _ _ => mem_univ _, h⟩)
    have h4 : q.reward ≤ r := by
      by_contra h
      exact h3 (by exact_mod_cast not_le.1 h)
    have h5 : (q.reward : ℝ) ≤ r := by exact_mod_cast h4
    linarith
  · rintro ⟨p, hp, hc⟩
    refine ⟨p.reward, links_iff.2 ⟨p, hp.1, hc, le_rfl⟩, fun h => ?_⟩
    obtain ⟨q, hq, -, hr⟩ := links_iff.1 h
    have := hp.2 q hq
    rw [cost_of_ends hp.1, cost_of_ends hq] at this
    linarith

/-- The rewards of two environments agree if both have their optimal paths in J, and the same
launches there. -/
lemma held_agree {T : ℝ} {J : Set ℤ}
    (he : ∀ r : ℝ, ∀ z : Cell.Tag, z.1 ∈ J → (Launch X r z ↔ Launch Y r z))
    (hX : Held T J i j X) (hY : Held T J i j Y) : cutReward X 0 T i j = cutReward Y 0 T i j :=
  reward_agree he ((held_iff 0).1 hX) ((held_iff 0).1 hY)

/-- All pairs of sites in I have their optimal path in J. -/
def AllHeld (T : ℝ) (I J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ i j : ℤ, i ∈ I → j ∈ I → Held T J i j X

lemma allHeld_visible (T : ℝ) (I J : Set ℤ) : Visible id (AllHeld T I J) := by
  have h (r : ℝ) (K : Set ℤ) (i j : ℤ) : Visible id (Links (-T) T 0 r {j} {i} K) :=
    links_read _ _ _ _ _ _ _
  exact Visible.all fun i => Visible.all fun j => (Visible.const (i ∈ I)).imp
    ((Visible.const (j ∈ I)).imp (Visible.ex fun r => (h _ J i j).and (h _ univ i j).neg))

/-! ### One law -/

variable {α : unitInterval} {T T' : Type} [MeasurableSpace T] [MeasurableSpace T']
  {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : T → Counts} {A : T → Cell.Bits} {N' : T' → Counts} {A' : T' → Cell.Bits}

/-- All environments have one law on the whole time line. -/
lemma axis_law (hm : MarkedClocks α μ N A) (hm' : MarkedClocks α ν N' A') :
    (μ.prod μ).map (wholeAxis N A) = (ν.prod ν).map (wholeAxis N' A') := by
  have hf : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have h : μ.map (Cell.stored N A) = ν.map (Cell.stored N' A') :=
    ((Cell.input_law hm hm').comp (Cell.store_meas.comp hf)).map_eq
  have m := Cell.stored_meas hm
  have m' := Cell.stored_meas hm'
  rw [wholeAxis, wholeAxis, ← Measure.map_prod_map μ μ m m, ← Measure.map_prod_map ν ν m' m', h]

/-- An event that can be read has one probability. -/
lemma visible_law (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) (hm' : MarkedClocks α ν N' A')
    {E : AxisZ → Prop} (hE : Visible id E) :
    (ν.prod ν) {w | E (wholeAxis N' A' w)} = (μ.prod μ) {w | E (wholeAxis N A w)} := by
  obtain ⟨B, mB, hB⟩ := hE
  have key {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
      {N : T → Counts} {A : T → Cell.Bits} (hm : MarkedClocks α μ N A) :
      (μ.prod μ) {w | E (wholeAxis N A w)} = (μ.prod μ).map (wholeAxis N A) B := by
    rw [Measure.map_apply (axis_meas hm) mB]
    refine measure_congr ?_
    filter_upwards [Shells.lineInput.2.2 α hα T μ N A hm] with w h
    exact (hB _ h.1).symm
  rw [key hm, key hm', axis_law hm hm']

/-- The rewards have one joint law. -/
theorem rewards_law (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hm' : MarkedClocks α ν N' A') {ι : Type} [Countable ι] (s t : ι → ℝ) (i j : ι → ℤ) :
    IdentDistrib (fun w k => cutReward (wholeAxis N A w) (s k) (t k) (i k) (j k))
      (fun w k => cutReward (wholeAxis N' A' w) (s k) (t k) (i k) (j k)) (μ.prod μ) (ν.prod ν) := by
  have mV := readers_measurable s t i j
  have h : IdentDistrib (wholeAxis N A) (wholeAxis N' A') (μ.prod μ) (ν.prod ν) :=
    ⟨(axis_meas hm).aemeasurable, (axis_meas hm').aemeasurable, axis_law hm hm'⟩
  have h1 := h.comp mV
  exact ((IdentDistrib.of_ae_eq h1.aemeasurable_fst (readers_ae hα hm s t i j)).symm.trans
    h1).trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd (readers_ae hα hm' s t i j))

/-! ### The probability -/

/-- **Confinement in every environment**, with constants that depend on the model only. -/
theorem held_probability (hα : 0 < (α : ℝ)) {v : ℝ → ℝ} (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) :
    ∃ (C D : ℝ) (q : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ ∀ K u : ℝ, 1 ≤ K → 1 ≤ u → ∀ᶠ t : ℝ in atTop,
      ∀ (y : ℤ) (T' : Type) [MeasurableSpace T'] (ν : Measure T') [IsProbabilityMeasure ν]
        (N' : T' → Counts) (A' : T' → Cell.Bits), MarkedClocks α ν N' A' →
        (ν.prod ν) {w | ¬ AllHeld t (siteWindow y (K * root t ^ 2))
          (siteWindow y (D * (K * u) ^ q * root t ^ 2)) (wholeAxis N' A' w)} ≤
            ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨S, ph, ⟨B₀, -, hcosts⟩, -, hcube⟩ := slabInputs α hα v hv T μ N A hm
  obtain ⟨b₁, b₂, t₁, hb₁, hb₂, hscale⟩ := scale_root ph.pos hcube
  obtain ⟨F, C₀, k, hF, hC₀, -, hcost⟩ := hcosts (1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨D, q, hD, key⟩ := optimal_confined (ε := 1 / 8) (k := k) ph hF
    (by norm_num) (by norm_num) hC₀
  let β := max 1 (1 / b₁ ^ 2)
  have hβ : 1 ≤ β := le_max_left _ _
  refine ⟨C₀, D * β ^ q * b₂ ^ 2, q, hC₀, ?_, fun K u hK hu => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hβ))
      (one_le_pow₀ hb₂)
  have hβK : 1 ≤ β * K := one_le_mul_of_one_le_of_one_le hβ hK
  filter_upwards [key (β * K) u hβK hu, eventually_ge_atTop S.t₀, eventually_ge_atTop t₁]
    with t h1 h2 h3 y T' _ ν _ N' A' hm'
  rw [visible_law hα hm hm' (allHeld_visible t _ _).neg]
  have t0 : 0 < t := ph.t₀_pos.trans_le h2
  have rt := root_pos t0
  obtain ⟨B1, B2⟩ := hscale t h3
  have W1 : b₁ ^ 2 * root t ^ 2 ≤ S.W t := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) B1 2
  have W2 : S.W t ≤ b₂ ^ 2 * root t ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (ph.pos t t0).le B2 2
  have near : K * root t ^ 2 ≤ β * K * S.W t := by
    have h4 : 1 ≤ β * b₁ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / b₁ ^ 2)) (sq_nonneg b₁)
      rwa [one_div_mul_cancel (by positivity)] at this
    have K0 : 0 ≤ K := by linarith
    calc K * root t ^ 2 ≤ β * b₁ ^ 2 * (K * root t ^ 2) :=
          le_mul_of_one_le_left (by positivity) h4
      _ = β * K * (b₁ ^ 2 * root t ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left W1 (by positivity)
  have far : D * (β * K * u) ^ q * S.W t ≤ D * β ^ q * b₂ ^ 2 * (K * u) ^ q * root t ^ 2 := by
    calc _ ≤ D * (β * K * u) ^ q * (b₂ ^ 2 * root t ^ 2) :=
          mul_le_mul_of_nonneg_left W2 (by positivity)
      _ = _ := by rw [mul_assoc β K u, mul_pow β]; ring
  have p := hcost t h2 (-t) y u hu
  rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)] at p
  refine le_trans (measure_mono_ae ?_) p
  filter_upwards [Shells.lineInput.2.2 α hα T μ N A hm] with w hw hn hcc
  refine hn fun i j hi hj => (held_iff (v 0)).2 ?_
  obtain ⟨p, hp, hc⟩ := h1 y i j _ (Shells.cuttingPlanarity _ hw.1).1 hw.2 hcc
    (le_trans hi near) (le_trans hj near)
  exact ⟨p, hp, fun b hb => le_trans (hc b hb) far⟩

end TetrominoDeposition.Goe
