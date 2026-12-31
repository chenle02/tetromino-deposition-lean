/-
Le Chen. The pinned stationary output controls a one-sided escape probability. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapStationaryWinnerTail
public import TetrominoDeposition.Ages.GapRowEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

lemma probe_output (G : X.GapSetup ν cap) {n : ℕ} (y : ℤ) {η : ℝ}
    (hp : ν.real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    (ν.prod X.law).real {u | Y.B n + (1/8)*|(y:ℝ)| * Y.H n < Y.out n u y} ≤
      η + ν.real {P | 1/8 < |Y.S n P|} := by
  have hν := G.limit.1
  have hl : HasLaw (Y.out n) ν (ν.prod X.law) := (G.inv.2 (Y.time n)
    (zero_le_one.trans (Y.one n))).1
  have he := hl.measureReal_eq (show MeasurableSet
    {P : Profile ℝ | Y.B n + (1/8)*|(y:ℝ)| * Y.H n < P y} from
    measurableSet_lt measurable_const (measurable_pi_apply y))
  refine he.trans_le ((measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hp le_rfl)))
  intro P hP
  change Y.B n + (1/8)*|(y:ℝ)| * Y.H n < P y at hP
  refine or_iff_not_imp_right.mpr fun hs => ?_
  have hs' : |Y.S n P| ≤ 1/8 := le_of_not_gt hs
  have hH := (G.H_pos (Y.one n)).le
  have hu : Y.affine n P y ≤ (1/8)*|(y:ℝ)| * Y.H n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)) hH
  change 1*Y.B n < |P y - Y.affine n P y|
  exact (show 1*Y.B n < P y - Y.affine n P y by linarith only [hP,hu]).trans_le
    (le_abs_self _)

include G in
lemma beyond_bound {n : ℕ} {l D z η : ℝ} (hz : 1 ≤ z)
    (hl : Y.H n ≤ l) (hD : 0 < D) (htail : X.Tails G.k G.K 0 (Y.time n) l D 0)
    (y : ℤ) (hy : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n)
    (hp : ν.real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    (ν.prod X.law).real (beyond X (Y.time n) y) ≤
      4*G.K*Real.exp (-G.k*z) + (η + ν.real {P | 1/8 < |Y.S n P|}) := by
  have hν := G.limit.1
  have ht := zero_le_one.trans (Y.one n)
  have hH := G.H_pos (Y.one n)
  have hf := probeFailure_bound G.line htail ht (hH.trans_le hl) hD hz y
  have hf' : (ν.prod X.law).real (univ ×ˢ probeFailure X (Y.time n) l D z y) ≤
      4*G.K*Real.exp (-G.k*z) := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
    exact hf
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hf' (Y.probe_output G y hp)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.kernel.1] with u hu
  intro hb
  refine or_iff_not_imp_left.mpr fun hs => ?_
  exact beyond_output G.line hu.1 hu.2 ht (G.B_pos (Y.one n)) hH hl hD hz hy
    (show (u.1,u.2) ∈ beyond X (Y.time n) y from hb) (fun h => hs ⟨mem_univ _,h⟩)

end GapRow

end TetrominoDeposition.Ages.Diagram
