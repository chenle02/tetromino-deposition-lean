/-
Le Chen. Chapter 20. The weighted block and its integrability. Adapted from
Cell.PowerReturnMoment.
-/
module

public import TetrominoDeposition.Sh.Tests.DisjointChance
public import TetrominoDeposition.Cell.PowerReturnClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Shells Anchor CuttingPlanarity
open Function
open scoped Classical

namespace SquareReturn

variable {I : ℝ → ℝ}

open Cell.Return (depthOf depth_moment depthOf_meas eight_exp)

def height (N : Ω → Counts) (m : ℕ) (ω : Ω) : ℝ := free (N ω) m 0

def endWeight (N : Ω → Counts) (θ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (8 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N m ω)

lemma height_meas (hl : AnchorLayer.{u}) (h : Clocks P N) (m : ℕ) :
    AEMeasurable (height N m) P :=
  (SquareBK.same_site hl.2.2.2.2.1 h (m : Time) 0).aemeasurable_snd

lemma height_int (hl : AnchorLayer.{u}) (h : Clocks P N) {θ : ℝ} (hθ : 0 ≤ θ) (t : Time) :
    Integrable (fun ω => Real.exp (θ * free (N ω) t 0)) P :=
  (hl.2.2.2.1.2 1 ⟨zero_lt_one,le_rfl⟩ Ω P N h (initialWindow t) 0 .output 0 θ hθ).1

omit [MeasurableSpace Ω] in
lemma no_chain {ω : Ω} {k m : ℕ} (hd : exactDepth (N ω)) (hle : depthOf N m ω ≤ k) :
    ¬chain (N ω) 0 (k+1) 0 (Ioc 0 (m : Time)) := by
  intro hc
  have g := (hd .output outputs inputs 0 (m:Time) zero_le 0 (k+1)).1
    ((chain_series _ _ _ _ _).1 hc)
  exact (Nat.not_succ_le_self k) (g.trans hle)

/-- The height is an integer bounded by depth. Even moves of
nonzero displacement pay one in this proof. -/
lemma height_nat (h : Clocks P N) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ z : ℕ, height N m ω = z ∧ z ≤ 4 * depthOf N m ω := by
  filter_upwards [search_event h] with ω hω
  obtain ⟨p,hp,hy,hw⟩ := (flat_max pathAgreement pathMaxima scoreMaxima hω.1
    (s := 0) (t := m) bot_le 0).1
  have hm : moves 1 (N ω) full 0 0 (Ioc 0 (m:Time)) p.word p.finish (Anchor.pay p) :=
    (moves_iff hω.1 (s := 0) bot_le).mpr ⟨p,hp,hy,rfl,rfl,rfl⟩
  obtain ⟨_,hr⟩ := hm.1
  have g := short_route hr (no_chain hω.2 (le_refl (depthOf N m ω)))
  rw [History.word,List.length_map] at g
  exact ⟨p.steps.length,hw,by omega⟩

/-- The weight against the exponential of the depth. -/
lemma weight_depth (h : Clocks P N) (m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∀ᵐ ω ∂P, endWeight N θ m ω ≤ 8 * Real.exp ((4*t+1) * depthOf N m ω) := by
  filter_upwards [height_nat h m] with ω ⟨z,hz,hzd⟩
  have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
  have hzd' : (z:ℝ) ≤ 4 * depthOf N m ω := by exact_mod_cast hzd
  have a : θ * height N m ω ≤ 4 * t * depthOf N m ω := by
    rw [hz]
    calc θ * z ≤ t * (4 * depthOf N m ω) :=
          mul_le_mul ht hzd' (Nat.cast_nonneg _) (h0.trans ht)
      _ = 4 * t * depthOf N m ω := by ring
  calc endWeight N θ m ω
      ≤ (8 * Real.exp (depthOf N m ω)) * Real.exp (4 * t * depthOf N m ω) :=
        mul_le_mul (eight_exp _) (Real.exp_le_exp.2 a) (Real.exp_pos _).le
          (by positivity)
    _ = 8 * Real.exp ((4*t+1) * depthOf N m ω) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

omit [MeasurableSpace Ω] in
lemma endWeight_nonneg (θ : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ endWeight N θ m ω := by
  unfold endWeight; positivity

lemma endWeight_int (hl : AnchorLayer.{u}) (h : Clocks P N) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    Integrable (endWeight N θ m) P := by
  have md : AEMeasurable (fun ω => (depthOf N m ω : ℝ)) P :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp_aemeasurable (depthOf_meas (marked h) m)
  have mw : AEMeasurable (endWeight N θ m) P :=
    ((md.const_mul 8).add_const 3).mul
      (Real.measurable_exp.comp_aemeasurable ((height_meas hl h m).const_mul θ))
  refine ((depth_moment (marked h) m (4*θ+1)).1.const_mul 8).mono' mw.aestronglyMeasurable ?_
  filter_upwards [weight_depth h m h0 le_rfl] with ω hω
  rwa [Real.norm_of_nonneg (endWeight_nonneg θ m ω)]

/-- The mean weight is at least one. -/
lemma endWeight_one (hl : AnchorLayer.{u}) (h : Clocks P N) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    1 ≤ ∫ ω, endWeight N θ m ω ∂P := by
  have a : ∫ _ω, (1:ℝ) ∂P ≤ ∫ ω, endWeight N θ m ω ∂P := by
    refine integral_mono_ae (integrable_const _) (endWeight_int hl h m h0) ?_
    filter_upwards [height_nat h m] with ω ⟨z,hz,_⟩
    have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
    have he : 1 ≤ Real.exp (θ * height N m ω) :=
      Real.one_le_exp (by rw [hz]; positivity)
    change 1 ≤ (8 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N m ω)
    nlinarith
  rwa [integral_const, probReal_univ, one_smul] at a

end SquareReturn

end TetrominoDeposition.Sh.AnchorTest
