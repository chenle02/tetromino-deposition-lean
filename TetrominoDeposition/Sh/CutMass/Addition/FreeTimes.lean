/-
Le Chen. A2, Chapter 20. Compare with a fixed slab of triple duration. Adapted from
Shells/Free/{Full,FullWeight,Combine} for the square reward.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.ScaleTarget
public import TetrominoDeposition.Sh.CutMass.Addition.FreeBridges
public import TetrominoDeposition.Sh.CutMass.Addition.FreeReader
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Closure
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square
public import TetrominoDeposition.Sh.AnchorCrossings.ClockSupply
public import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Free (Between bin anchor cuts cuts_countable)

open Refill (cost)
open Shells.Free (prefactor triple_scale triple_bound triple_penalty associated_integral)
open Crossing.Slab (ShortAt)
open Crossing.Slab.III2.Panel (BinsWith)

universe u

section

variable {S : Scales} {a s v C : ℝ} {z i j : ℤ} {X : AxisZ} {p : History}

lemma extend_candidate (hc : Cutting X) (h : Bridges S v C a s z i j X)
    (hp : Free.Candidate S a s z i j X p) :
    ∃ w : History, Diameter.panel (a-s) (3*s) X w ∧
      w.start = anchor S s z i ∧ w.finish = anchor S s z j ∧
      cost v w ≤ 2*C*S.B s - gain v p := by
  obtain ⟨⟨hv,_,_,hi,hj⟩,l,hl,u,hu,_,hl',hu'⟩ := hp
  obtain ⟨q,⟨hq,hqi,hqe⟩,hqv⟩ := h.1 l hl _ hi
  obtain ⟨r,⟨hr,hri,hre⟩,hrv⟩ := h.2 u hu _ hj
  obtain ⟨hm,hf⟩ := Diameter.splice_two hc hq (show p.Across X none _ _ from ⟨hv,hl',hu'⟩) hqe
  obtain ⟨hw,he⟩ := Diameter.splice_two hc hm hr (hf.trans hri.symm)
  let w := (q.join p).join r
  change Diameter.panel (a-s) (3*s) X w at hw
  refine ⟨w,hw,hqi,he.trans hre,?_⟩
  have hd : w.duration = q.duration + p.duration + r.duration := by
    simp only [History.duration,hw.2.1,hw.2.2,hq.2.1,hq.2.2,hl',hu',hr.2.1,hr.2.2]
    ring
  rw [cost,hd,gain_eq,show Anchor.pay w = Anchor.pay q + Anchor.pay p + Anchor.pay r by
    simp only [w,Crossing.splice_join_pay]]
  unfold cost at hqv hrv
  linarith only [hqv,hrv]

end

variable {S : Scales} {v : ℝ → ℝ} {s a C τ Z : ℝ} {z i j : ℤ} {p : History} {X : AxisZ}

def Penalized (S : Scales) (v a s : ℝ) (z i : ℤ) (X : AxisZ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ w, Diameter.panel (a-s) (3*s) X w →
    w.start = anchor S s z i →
    |(w.displacement:ℝ)| / (2*S.W (3*s)) - Z ≤ cost v w / S.B (3*s)

lemma full_weight (h : S.Physical v) (hs : S.t₀ ≤ s) (ht : 0 < τ)
    (hc : Cutting X) (hf : Bridges S (v 0) C a s z i j X)
    (hz : Penalized S (v 0) a s z i X Z) (hp : Free.Candidate S a s z i j X p) :
    weight S (v 0) (τ/2) s p ≤ ENNReal.ofReal (prefactor τ C i j * Real.exp (τ*Z)) := by
  obtain ⟨w,hw,hi,hj,he⟩ := extend_candidate hc hf hp
  have hpen := le_trans (sub_le_sub (triple_penalty h hs hi hj) (le_refl Z)) (hz.2 w hw hi)
  obtain ⟨h₁,h₂,_⟩ := triple_scale h hs
  have hb := h.pos s (zero_lt_one.trans_le (h.t₀_ge.trans hs))
  have hv := triple_bound (abs_nonneg _) hz.1 hb h₁ h₂ hpen he
  unfold weight prefactor
  rw [← Real.exp_add,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hv ht.le]

lemma penalized_of_bin (h : S.Physical v) (hs : 0 < s)
    (hz : 0 ≤ Z)
    (hpen : ∀ w, Diameter.panel (a-s) (3*s) X w →
      (w.start:ℝ) ∈ Ico (anchor S s z i : ℝ) (anchor S s z i + S.W (3*s)) →
      |(w.displacement:ℝ)| / (2*S.W (3*s)) - Z ≤ cost (v 0) w / S.B (3*s)) :
    Penalized S (v 0) a s z i X Z := by
  refine ⟨hz,fun w hw hi => hpen w hw ?_⟩
  rw [hi]
  exact ⟨le_rfl,lt_add_of_pos_right _ (Diameter.power_width_pos h (by positivity))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ}

/-- The comparison at duration 3s absorbs both connections. Positive
association charges at most twice the fixed-duration moment. -/
lemma estimate (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (hv : 0 ≤ v 0) (h : S.Physical v)
    (hclock : Diameter.ClockLaw μ) (hj : ShortAt P f S v)
    {K t₁ : ℝ} (hτ : 0 < τ) (hK : 0 < K) (ht₁ : S.t₀ ≤ t₁) (bins : BinsWith τ K t₁ P f S (v 0)) :
  ∃ rate c C : ℝ, 0 < rate ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ a : ℝ, ∀ z i j : ℤ, ∃ Z : AxisZ → ℝ,
      Measurable Z ∧ (Diameter.Region.mk a (a+s) univ).Local Z ∧
      (∀ X, 0 ≤ Z X) ∧
      (∀ X, RegularAxis X → FiniteSearch X → Moment S (v 0) rate a s z i j X (Z X)) ∧
      Integrable Z μ ∧ (∫ X, Z X ∂μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|) := by
  obtain ⟨C,_,hC⟩ := connectors hf hg hc h hj
  have hr := half_pos hτ
  refine ⟨τ/2,τ/12,2 * Real.exp (τ*C) * K,hr,by positivity,by positivity,?_⟩
  filter_upwards [hC,eventually_ge_atTop t₁] with s hcs hts a z i j
  have hs := ht₁.trans hts
  have hs₀ : 0 < s := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have hb := h.pos s hs₀
  obtain ⟨F,hF,hinc,hhalf⟩ := hcs a z i j
  obtain ⟨V,hm,hl,he,ha⟩ := tails hf hg hc hclock hv hr hs₀ hb a z i j
  refine ⟨fun X => (V X).toReal,hm.ennreal_toReal,
    fun X Y hx hy hh => congrArg ENNReal.toReal (hl X Y hx hy hh),
    fun X => ENNReal.toReal_nonneg,?_,?_⟩
  · intro X hx hfin
    obtain ⟨w,hw,heq,hbest⟩ := value_exact (a := a) (z := z) (i := i) (j := j)
      hx (hc _ hx) hfin hv hr hs₀ hb
    change Moment _ _ _ _ _ _ _ _ _ (V X).toReal
    rw [he X hx,heq,ENNReal.toReal_ofReal hw]
    exact hbest
  obtain ⟨Z,hmZ,_,hi,hk,hZ⟩ :=
    bins (3*s) (by linarith only [hs₀,hts]) (a-s) (anchor S s z i)
  rw [hf.map_eq] at hi hk
  let A := prefactor τ C i j
  have hA : 0 < A := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let U (X : AxisZ) := A * Real.exp (τ*Z X)
  have hU : Measurable U := measurable_const.mul (measurable_const.mul hmZ).exp
  have hdom : ∀ᵐ ω ∂P, f ω ∈ F → V (f ω) ≤ ENNReal.ofReal (U (f ω)) := by
    filter_upwards [hg,hZ] with ω hx hz hmem
    rw [he _ hx]
    by_contra! hbad
    obtain ⟨p,hp,hgt⟩ := candidate_approx hx (hc _ hx) hv hr hs₀ hb hbad
    exact hgt.not_ge (full_weight h hs hτ (hc _ hx) ((hF.2 _ hx).mp hmem)
      (penalized_of_bin h hs₀ hz.1 hz.2) hp)
  obtain ⟨hI,hE⟩ := associated_integral hf hm (hi.const_mul A) hU
    (fun X => mul_pos hA (Real.exp_pos _)) hF.1 hhalf (ha F hF.1 hinc) hdom
  refine ⟨hI,hE.trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hA.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold A prefactor
  ring

/-- P:sh-count A2. The same V2 input supplies the short joins and
the full-duration estimate. The constants are uniform over both bins. -/
theorem freeTimesFromScale : FreeTimesFromScale.{u} := by
  intro hV g S hg hS Ω _ P _ N hn Q
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  let f := Cell.stored N (fun _ => full)
  have hm' : Measurable f := Cell.stored_meas hm
  have hf : MeasurePreserving (Prod.map f f) (P.prod P) (Q.prod Q) :=
    ⟨hm'.prodMap hm', (Measure.map_prod_map P P hm' hm').symm⟩
  have hr := (Crossing.Slab.III2.Panel.axis_world hm).regular
  obtain ⟨C₀,c₀,t₀,hC,hc,_,H⟩ := Crossing.Slab.III2.fixed_tails hV hg hS
  have hpen : Crossing.Slab.III2.Panel.Penalty.{u} (g 0) S.B t₀ C₀ c₀ :=
    fun W _ R _ L hL T ht y hy => (H W R L hL T ht y hy).1
  have hbins := Crossing.Slab.III2.Panel.uniform_bins Crossing.Slab.III2.facts hS hC hc hm hpen
  have hK : 0 < Diameter.levelBound C₀ (c₀/2) := by
    have : 0 < 1 - Real.exp (-(c₀/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    unfold Diameter.levelBound
    positivity
  exact estimate hf hr (fun X hx => (lineInput.{u}.2.1 X hx).1)
    (Crossing.Slab.III2.speed hg).2.2.1 hS (Crossing.clock_supply hn).2.1
    ((Crossing.Slab.fromDirections hV).2 g S hg hS Ω P N hn)
    (half_pos hc) hK (le_max_left _ _) hbins

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
