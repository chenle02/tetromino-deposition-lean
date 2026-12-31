/-
Le Chen. L:mix-count-meetings: the path penalty on the film from the
displacement bound (E:mix-10, B7), with one rate and one constant for all fractions 0 < α ≤ 1.
A path of cost C and displacement x satisfies |x| / (2 T²) - Z ≤ C / T, where Z has an
exponential moment and T is the scale at the duration of the band. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FreeScores.Reduce
public import TetrominoDeposition.Mix.Interior.Bridge
public import TetrominoDeposition.Shells.Diameter.Levels
import TetrominoDeposition.Shells.Tilted.UniformBins
import TetrominoDeposition.Ages.SlabScore
import TetrominoDeposition.Ages.SlabCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.FreeScores

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Graphical (Time)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- A path from x with q launches in sticky duration r violates the penalty at the level u. -/
def Violates (r T : ℝ) (x : ℤ) (u : ℝ) (i j q : ℤ) : Prop :=
  i = x ∧ u < |(j:ℝ) - i| / (2 * T ^ 2) - pathCost X r q / T

/-- A route that violates the penalty at the level z is in the event of E:mix-10. -/
lemma route_excess {r T z : ℝ} (hr : 0 < r) (hT : 0 < T) (x : ℤ) :
    X.law.real (Interior.RouteEvent X (Violates X r T x z) (X.physical r)) ≤
      X.law.real (X.excess 0 r (1 / T) T 0 r z x x) := by
  have := X.prob
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Cell.search_event X.clocks.1] with ω hn ⟨cs, i, y, q, hq, hi, hC⟩
  subst hi
  have hw : q ∈ Cell.weightsAt (X.N ω) (Cell.marks (X.B ω)) 0 (X.physical r) y i := ⟨cs, hq⟩
  have hne : Cell.passage (X.N ω) (Cell.marks (X.B ω)) 0 (X.physical r) y i ≠ ⊥ := fun h => by
    rw [Cell.passage_bot] at h
    exact (h ▸ hw : q ∈ (∅ : Set ℤ))
  obtain ⟨k, hk, -⟩ := Cell.optimal_weight hn.1 zero_le hne
  have hle : q ≤ k := ((Cell.passage_coe hn.1 zero_le).1 hk).2 hw
  refine ⟨r, ⟨hr.le, le_rfl⟩, i, ⟨le_rfl, le_rfl⟩, y,
    X.d * k - X.drift * r + 0 * ((y:ℝ) - i), ⟨k, ?_, rfl⟩, ?_⟩
  · have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
    rw [sub_self, X.slab_start, X.slab_finish le_rfl hr.le, h0, zero_add]
    exact hk
  · have h2 : X.d * q ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hle) X.d_pos.le
    have h3 := mul_lt_mul_of_pos_right hC hT
    have e : (|(y:ℝ) - i| / (2 * T ^ 2) - pathCost X r q / T) * T =
        1 / T / 2 * |(y:ℝ) - i| - pathCost X r q := by
      field_simp
    rw [e] at h3
    simp only [pathCost] at h3
    simp only [zero_mul, sub_zero, add_zero]
    linarith

/-- The penalty for one diagram: from the tail of E:mix-10 at the duration r of the band. -/
theorem penalty_of_tail {r T c C : ℝ} (hr : 0 < r) (hT : 0 < T) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ z : ℝ, 0 < z → ∀ x : ℤ,
      X.law.real (X.excess 0 r (1 / T) T 0 r z x x) ≤ C * Real.exp (-(c * z)))
    (a : ℝ) (x : ℤ) : ∃ Z : AxisZ → ℝ, Measurable Z ∧
      Integrable (fun Y => Real.exp (c/2 * Z Y)) (filmLaw X) ∧
      (∫ Y, Real.exp (c/2 * Z Y) ∂filmLaw X) ≤ Diameter.levelBound C (c/2) ∧
      ∀ᵐ ω ∂X.law.prod X.law, Penalty X a (r / X.α) T x (film X ω) (Z (film X ω)) := by
  have := X.prob
  have hf := film_preserving X
  have : IsProbabilityMeasure (filmLaw X) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hphys : (X.physical r : ℝ) = r / X.α := Real.coe_toNNReal _ (div_pos hr X.pos).le
  choose A hA using fun n : ℕ =>
    Interior.pathEvent_reads (Violates X r T x ((n:ℝ)+1)) a (X.physical r)
  have hreg := (film_regular X).mono fun _ h => h.1
  have htail (n : ℕ) : (filmLaw X).real (A n) ≤ C * Real.exp (-(2*(c/2)*((n:ℝ)+1))) := by
    have e : (filmLaw X).real (A n) = (X.law.prod X.law).real
        {ω | Interior.PathEvent (Violates X r T x ((n:ℝ)+1)) a (X.physical r) (film X ω)} := by
      rw [filmLaw,map_measureReal_apply hf.measurable (hA n).1]
      refine measureReal_congr ?_
      filter_upwards [hreg] with ω hω using (hA n).2 _ hω
    rw [e,show 2*(c/2)*((n:ℝ)+1) = c*((n:ℝ)+1) by ring]
    exact (Interior.film_le X _ a _).trans
      ((route_excess X hr hT x).trans (h _ (by positivity) x))
  obtain ⟨hi,hb,hae⟩ := Diameter.levels (fun n => (hA n).1) hC (half_pos hc) htail
  refine ⟨Diameter.levelVar (c/2) A,Diameter.levelVar_meas _ fun n => (hA n).1,hi,hb,?_⟩
  filter_upwards [ae_of_ae_map hf.measurable.aemeasurable hae,hreg] with ω hω hY
  refine ⟨zero_le_one.trans (Diameter.one_le_levelVar (half_pos hc) A _),fun w hw hx => ?_⟩
  have hcost : X.d * w.cost (speed₀ X) = pathCost X r w.reward := by
    rw [← Interior.cost_scaled X,History.cost,Diameter.panel_duration hw]
    rfl
  have := hω (|(w.displacement:ℝ)| / (2 * T ^ 2) - X.d * w.cost (speed₀ X) / T) fun n hn =>
    ((hA n).2 _ hY).mpr ⟨w,hphys.symm ▸ hw,hx,by
      rwa [hcost,History.displacement,Int.cast_sub] at hn⟩
  linarith

/-- The path penalty with common constants: the input (a) of `free_scores` at the duration r. -/
theorem uniform_penalty (h : UniformDisplacement.{v}) : ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r T : ℝ), 1 ≤ r → IsScale X r T →
      ∀ (a : ℝ) (x : ℤ), ∃ Z : AxisZ → ℝ, Measurable Z ∧
        Integrable (fun Y => Real.exp (τ * Z Y)) (filmLaw X) ∧
        (∫ Y, Real.exp (τ * Z Y) ∂filmLaw X) ≤ K ∧
        ∀ᵐ ω ∂X.law.prod X.law, Penalty X a (r / X.α) T x (film X ω) (Z (film X ω)) := by
  obtain ⟨_,c,C,-,hc,hC,h⟩ := h
  refine ⟨c/2,Diameter.levelBound C (c/2),half_pos hc,
    Tilted.levelBound_pos hC (half_pos hc),fun S _ X r T hr hT => ?_⟩
  refine penalty_of_tail X (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hT.1) hc hC ?_
  intro z hz x
  refine (h S X r T hr hT).1 z hz x x le_rfl ?_
  rw [sub_self]
  positivity

end TetrominoDeposition.Mix.FreeScores
