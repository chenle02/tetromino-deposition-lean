/-
Le Chen. L:mix-a33: the largest violation of E:mix-10 by the paths of one
piece whose output lies in one bin. It is a measurable function of the clocks of the piece,
and its tail is the tail of E:mix-10.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Cell.PhysicalModulusBridge
import TetrominoDeposition.Cell.PhysicalScaleRatioLength
import TetrominoDeposition.Cell.PhysicalScaleRatioMeas
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell Endgame PathMotion
open Ages (Diagram)
open Cell.PhysicalScaleRatio Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The best reward of the piece into the site y, with the price u |x - y| of its displacement. -/
def priced (r u : ℝ) (y : ℤ) (R : Counts × Marks) : ℝ :=
  max (flow realStep R.1 R.2 0 (fun x : ℤ => u * ((x:ℝ) - y)) (X.physical r) y)
    (flow realStep R.1 R.2 0 (fun x : ℤ => u * ((y:ℝ) - x)) (X.physical r) y)

/-- The largest violation of the line of E:mix-10 over the outputs in [i, j], in units of A. -/
def worst (r A : ℝ) {i j : ℤ} (h : i ≤ j) (R : Counts × Marks) : ℝ :=
  (Finset.Icc i j).sup' (Finset.nonempty_Icc.2 h) fun y =>
    (X.d * priced X r (1 / (2*A*X.d)) y R - X.drift * r - r * X.speed 0) / A

lemma priced_meas (r u : ℝ) (y : ℤ) : Measurable (priced X r u y) :=
  (measurable_flow_on_record 0 (X.physical r) _ y).max
    (measurable_flow_on_record 0 (X.physical r) _ y)

lemma worst_meas (r A : ℝ) {i j : ℤ} (h : i ≤ j) : Measurable (worst X r A h) := by
  have hm := Finset.measurable_sup' (Finset.nonempty_Icc.2 h)
    (f := fun (y : ℤ) (R : Counts × Marks) =>
      (X.d * priced X r (1 / (2*A*X.d)) y R - X.drift * r - r * X.speed 0) / A)
    fun y _ => ((((priced_meas X r _ y).const_mul _).sub_const _).sub_const _).div_const _
  convert hm using 1
  funext R
  simp only [worst, Finset.sup'_apply]

lemma worst_le_iff {R : Counts × Marks} (hR : good R.1) {r A z : ℝ} (hA : 0 < A) {i j : ℤ}
    (h : i ≤ j) : worst X r A h R ≤ z ↔ ∀ y ∈ Icc i j, ∀ x q : ℤ,
      q ∈ weightsAt R.1 R.2 0 (X.physical r) x y →
        gain X r q + |(x:ℝ) - y| / (2*A) ≤ z * A := by
  have hd := X.d_pos
  have hu : 0 ≤ 1 / (2*A*X.d) := by positivity
  simp only [worst, Finset.sup'_le_iff, Finset.mem_Icc, mem_Icc]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  have h1 : (X.d * priced X r (1 / (2*A*X.d)) y R - X.drift * r - r * X.speed 0) / A ≤ z ↔
      priced X r (1 / (2*A*X.d)) y R ≤ (z * A + X.drift * r + r * X.speed 0) / X.d := by
    rw [div_le_iff₀ hA, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  rw [h1, priced, max_le_iff, ← abs_linear_flow_iff hR hu]
  refine forall_congr' fun x => forall_congr' fun q => forall_congr' fun _ => ?_
  rw [le_div_iff₀ hd, gain]
  have h2 : (1 / (2*A*X.d) * |(x:ℝ) - y| + q) * X.d = |(x:ℝ) - y| / (2*A) + X.d * q := by
    field_simp
  rw [h2]
  constructor <;> intro h <;> linarith

variable {X}

/-- The clocks of the piece (e, e + r], moved back to start at 0. -/
def pieceRecord (X : Diagram S) (e r : ℝ) (ω : S) : Counts × Marks :=
  modSlab (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical e + X.physical r)

lemma worst_piece_iff {ω : S} (hn : good (X.N ω)) {e r A z : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hA : 0 < A) {i j : ℤ} (h : i ≤ j) :
    worst X r A h (pieceRecord X e r ω) ≤ z ↔ ∀ y ∈ Icc i j, ∀ (cs : List ℤ) (x q : ℤ),
      runs X ω e (e+r) cs x y q → gain X r q + |(x:ℝ) - y| / (2*A) ≤ z * A := by
  rw [worst_le_iff X (R := pieceRecord X e r ω) (good_modSlab hn _ _ _) hA h]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  have h1 (x q : ℤ) : q ∈ weightsAt (pieceRecord X e r ω).1 (pieceRecord X e r ω).2 0
      (X.physical r) x y ↔ ∃ cs, runs X ω e (e+r) cs x y q := by
    rw [pieceRecord, weightsAt_modSlab_iff hn _ _ _ _ _ le_rfl, add_zero,
      ← X.physical_add he hr]
    rfl
  simp only [h1]
  exact ⟨fun h cs x q hq => h x q ⟨cs, hq⟩, fun h x q ⟨cs, hq⟩ => h cs x q hq⟩

/-- Every path of the piece pays for its displacement, up to the largest violation. -/
lemma gain_le_worst {ω : S} (hn : good (X.N ω)) {e r A : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hA : 0 < A) {i j : ℤ} (h : i ≤ j) {cs : List ℤ} {x y q : ℤ} (hy : y ∈ Icc i j)
    (hq : runs X ω e (e+r) cs x y q) :
    gain X r q + |(x:ℝ) - y| / (2*A) ≤ worst X r A h (pieceRecord X e r ω) * A :=
  (worst_piece_iff hn he hr hA h).1 le_rfl y hy cs x q hq

/-- The tail of the largest violation is at most the probability of the excess event of E:mix-10,
which does not depend on the age e. -/
lemma worst_tail {e r A : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hA : 0 < A) {i j : ℤ} (h : i ≤ j)
    (z : ℝ) : X.law.real {ω | z < worst X r A h (pieceRecord X e r ω)} ≤
      X.law.real (X.excess 0 r (1/A) A 0 r z i j) := by
  rw [← excess_law X hr (le_add_of_nonneg_left he) (by positivity) A z i j]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1] with ω hω hz
  by_contra hn
  refine absurd hz (not_lt.2 ((worst_piece_iff hω.1 he hr hA h).2 fun y hy cs x q hq => ?_))
  refine gain_le X hω.1 hn hr le_rfl (le_add_of_nonneg_left he) hy (cs := cs) ?_
  rwa [add_sub_cancel_right]

end TetrominoDeposition.Mix.PathCost
