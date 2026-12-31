/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. The weighted block and its
integrability. Adapted from Cell.PowerReturnMoment.
-/
module

public import TetrominoDeposition.Sh.Tests.LocalWord
public import TetrominoDeposition.Sh.UprightRate.DisjointChance
public import TetrominoDeposition.Cell.PowerReturnClosure
import TetrominoDeposition.Sh.AnchorProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.Return (depthOf depth_moment depthOf_meas)

def height (N : Ω → Counts) (m : ℕ) (ω : Ω) : ℝ := free (N ω) m 0

def endWeight (N : Ω → Counts) (θ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (16 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N m ω)

lemma height_meas (h : Clocks P N) (m : ℕ) :
    AEMeasurable (height N m) P :=
  (BK.same_site h (m : Time) 0).aemeasurable_snd

lemma height_int (h : Clocks P N) {θ : ℝ} (hθ : 0 ≤ θ) (t : Time) :
    Integrable (fun ω => Real.exp (θ * free (N ω) t 0)) P :=
  (Sh.anchorLayer.{u}.2.2.2.1.2 (3/4) ⟨by norm_num,by norm_num⟩ Ω P N h
    (initialWindow t) 0 .output 0 θ hθ).1

omit [MeasurableSpace Ω] in
lemma no_chain {ω : Ω} {k m : ℕ} (hd : exactDepth (N ω)) (hle : depthOf N m ω ≤ k) :
    ¬chain (N ω) 0 (k+1) 0 (Ioc 0 (m : Time)) := by
  intro hc
  have g := (hd .output outputs inputs 0 (m:Time) zero_le 0 (k+1)).1
    ((chain_series _ _ _ _ _).1 hc)
  exact (Nat.not_succ_le_self k) (g.trans hle)

/-- The flat score at any window is the best reward of a path from its output. -/
lemma flat_max {n : Counts} {s t : Time} (hn : good n) (hst : s ≤ t) (i : ℤ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧ pay p = v}
      (Sh.score (3/4) n full i ⟨(s,t),hst⟩ .output 0) := by
  have h := ((PathProof.agreement n hn).2 s t hst i).2.2 0
  simp only [tilted,zero_mul,add_zero] at h
  exact h

lemma pay_range {n : Counts} {s t : Time} {p : History} (hn : good n) (hst : s ≤ t)
    (hp : path n (pre t) (pre s) p) :
    (3/4:ℝ) * p.steps.length ≤ pay p ∧ pay p ≤ p.steps.length ∧
      |(p.finish:ℝ) - p.start| ≤ p.steps.length := by
  have h := ((PathProof.geometry.2 n hn).2 _ _ (span_pre hst)).2.2 p hp
  exact ⟨h.2.1,h.2.2.1,by exact_mod_cast h.2.2.2.1⟩

/-- Four times the height is an integer, and the depth bounds it. -/
lemma height_nat (h : Clocks P N) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ z : ℕ, height N m ω = (z:ℝ)/4 ∧ z ≤ 16 * depthOf N m ω := by
  filter_upwards [search_event h] with ω hω
  obtain ⟨p,hp,hy,hw⟩ := (flat_max hω.1 (s := 0) (t := m) bot_le 0).1
  obtain ⟨⟨_,hr⟩,_⟩ := (PathProof.moves_iff hω.1 (s := 0) bot_le).mpr ⟨p,hp,hy,rfl,rfl,rfl⟩
  have g := AnchorTest.short_route hr (no_chain hω.2 (le_refl (depthOf N m ω)))
  rw [History.word,List.length_map] at g
  obtain ⟨h₁,h₂,_⟩ := pay_range hω.1 bot_le hp
  have h0 : (0:ℝ) ≤ p.steps.length := Nat.cast_nonneg _
  have e : pay p = (Bar.historyReward p : ℝ)/4 := rfl
  have pos : 0 ≤ Bar.historyReward p := by
    exact_mod_cast (show (0:ℝ) ≤ Bar.historyReward p by linarith)
  have top : Bar.historyReward p ≤ 4 * (p.steps.length : ℤ) := by
    exact_mod_cast (show (Bar.historyReward p : ℝ) ≤ 4 * p.steps.length by linarith)
  obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le pos
  refine ⟨z,?_,by omega⟩
  change free (N ω) m 0 = _
  rw [show free (N ω) m 0 = pay p from hw.symm,e,hz,Int.cast_natCast]

lemma sixteen_exp (d : ℕ) : 16 * (d:ℝ) + 3 ≤ 16 * Real.exp d := by
  linarith [Real.add_one_le_exp (d:ℝ)]

/-- The weight against the exponential of the depth. -/
lemma weight_depth (h : Clocks P N) (m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∀ᵐ ω ∂P, endWeight N θ m ω ≤ 16 * Real.exp ((4*t+1) * depthOf N m ω) := by
  filter_upwards [height_nat h m] with ω ⟨z,hz,hzd⟩
  have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
  have hzd' : (z:ℝ) ≤ 16 * depthOf N m ω := by exact_mod_cast hzd
  have a : θ * height N m ω ≤ 4 * t * depthOf N m ω := by
    rw [hz]
    calc θ * ((z:ℝ)/4) ≤ t * (4 * depthOf N m ω) :=
          mul_le_mul ht (by linarith) (by positivity) (h0.trans ht)
      _ = 4 * t * depthOf N m ω := by ring
  calc endWeight N θ m ω
      ≤ (16 * Real.exp (depthOf N m ω)) * Real.exp (4 * t * depthOf N m ω) :=
        mul_le_mul (sixteen_exp _) (Real.exp_le_exp.2 a) (Real.exp_pos _).le
          (by positivity)
    _ = 16 * Real.exp ((4*t+1) * depthOf N m ω) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

omit [MeasurableSpace Ω] in
lemma endWeight_nonneg (θ : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ endWeight N θ m ω := by
  unfold endWeight; positivity

lemma endWeight_int (h : Clocks P N) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    Integrable (endWeight N θ m) P := by
  have md : AEMeasurable (fun ω => (depthOf N m ω : ℝ)) P :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp_aemeasurable
      (depthOf_meas (AnchorTest.marked h) m)
  have mw : AEMeasurable (endWeight N θ m) P :=
    ((md.const_mul 16).add_const 3).mul
      (Real.measurable_exp.comp_aemeasurable ((height_meas h m).const_mul θ))
  refine ((depth_moment (AnchorTest.marked h) m (4*θ+1)).1.const_mul 16).mono'
    mw.aestronglyMeasurable ?_
  filter_upwards [weight_depth h m h0 le_rfl] with ω hω
  rwa [Real.norm_of_nonneg (endWeight_nonneg θ m ω)]

/-- The mean weight is at least one. -/
lemma endWeight_one (h : Clocks P N) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    1 ≤ ∫ ω, endWeight N θ m ω ∂P := by
  have a : ∫ _ω, (1:ℝ) ∂P ≤ ∫ ω, endWeight N θ m ω ∂P := by
    refine integral_mono_ae (integrable_const _) (endWeight_int h m h0) ?_
    filter_upwards [height_nat h m] with ω ⟨z,hz,_⟩
    have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
    have he : 1 ≤ Real.exp (θ * height N m ω) :=
      Real.one_le_exp (by rw [hz]; positivity)
    change 1 ≤ (16 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N m ω)
    nlinarith
  rwa [integral_const, probReal_univ, one_smul] at a

end Return

end TetrominoDeposition.Sh.Upright.Gain
