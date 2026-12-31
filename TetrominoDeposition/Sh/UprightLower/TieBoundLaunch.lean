/- Le Chen. I6. Adapted from Sh/Lower/TieBoundLaunch. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.TieDef
public import TetrominoDeposition.Sh.UprightGrowth.Physical

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical
open Cell (ClockField)
open Cell.Competition (launchAt one_le_cap launch_list)

lemma short_length (om c : ℝ) (L : ℕ) :
    ∃ Δ : Time, 0 < Δ ∧ Δ ≤ 1 ∧
      6*(Δ:ℝ) ≤ Real.exp (-(c * (2:ℝ)^((L:ℝ) * (1-om)))) := by
  let v := Real.exp (-(c * (2:ℝ)^((L:ℝ) * (1-om))))
  have hv : 0 < v / 6 := by unfold v; positivity
  refine ⟨min 1 (v/6).toNNReal,lt_min one_pos (Real.toNNReal_pos.mpr hv),min_le_left _ _,?_⟩
  have h := NNReal.coe_le_coe.mpr (min_le_right (1 : Time) (v/6).toNNReal)
  rw [Real.coe_toNNReal _ hv.le] at h
  change 6 * _ ≤ v
  linarith

def shortTests (s Δ : Time) (i : ℤ) : ℕ → Set ClockField
  | 0 => launchAt s Δ i
  | _ + 1 => ∅

lemma short_list {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : Clocks P N) {om K c : ℝ} (hK : 2 ≤ K)
    (L : ℕ) {Δ : Time} (h1 : Δ ≤ 1)
    (hp : 6*(Δ:ℝ) ≤ Real.exp (-(c * (2:ℝ)^((L:ℝ) * (1-om))))) (s : Time) (i : ℤ) :
    Cell.Redraw.TestList P N (fun _ => full) s i om (1/8) K c (8*2^L)
      (fun e => e+L) (fun _ => 0) (fun _ => 0) (fun _ => univ) (shortTests s Δ i) := by
  have h := launch_list (om:=om) (c:=c) (show MarkedClocks 1 P N (fun _ => full) from Cell.all_true (Growth.inputs hc)) hK L h1 hp s i
  refine ⟨fun e => ⟨?_,MeasurableSet.univ,?_,?_⟩,fun x j => ?_⟩
  · have : (2:ℝ)^L ≤ 2^(e+L) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only; linarith
  · cases e with
    | zero => simpa only [shortTests,zero_add] using (h.1 0).2.2.1
    | succ e => exact Cell.SpatialTest.isLocal_empty _
  · cases e with
    | zero => simpa only [shortTests,zero_add] using (h.1 0).2.2.2
    | succ e => simp [shortTests]
  · refine le_trans ?_ (one_le_cap (by linarith : (1:ℝ) ≤ K) j)
    rw [Set.encard_le_one_iff]
    rintro k k' ⟨hk,-⟩ ⟨hk',-⟩
    dsimp only at hk hk'
    omega

end TetrominoDeposition.Sh.Upright.Ties
