/-
Le Chen. Bounded maximum increments and telescoping along one trajectory. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RateTarget
public import TetrominoDeposition.Ring.StationaryCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def bump (f : Surface L) (a : Letter L) := peak (launch f a) - peak f

def delta (i : ℕ) (p : Surface L × Stream L) := bump (evolve i p) (p.2 i)

def peakSum (n : ℕ) : Surface L × Stream L → ℝ := ∑ i ∈ Finset.range n, delta i

lemma shift_peak (f : Surface L) (d : ℝ) :
    peak (fun x => f x + d) = peak f + d := by
  obtain ⟨x,hx⟩ := peak_attained (fun x => f x + d)
  obtain ⟨y,hy⟩ := peak_attained f
  exact le_antisymm (hx.trans_le (add_le_add_left (le_peak f x) _))
    (hy ▸ le_peak (fun x => f x+d) y)

lemma bump_bounds {a : Letter L} (ha : Landing.width a.2 < L) (f : Surface L) :
    0 ≤ bump f a ∧ bump f a ≤ 4 := by
  obtain ⟨x,hx⟩ := peak_attained f
  have hw : Fits [a] := fun b hb => (List.mem_singleton.mp hb).symm ▸ ha
  refine ⟨sub_nonneg.mpr (hx.trans_le ((launch_grows ha f x).trans (le_peak _ _))),?_⟩
  apply sub_le_iff_le_add'.mpr
  refine (peak_upper hw f).trans (add_le_add le_rfl ?_)
  obtain ⟨y,hy⟩ := peak_attained (run [a] (0 : Surface L))
  rw [hy]
  simpa only [List.length_singleton,Nat.cast_one,mul_one] using run_bound hw y

lemma bump_relative {a : Letter L} (ha : Landing.width a.2 < L) (f : Surface L) :
    bump (relative f) a = bump f a := by
  have hw : Fits [a] := fun b hb => (List.mem_singleton.mp hb).symm ▸ ha
  change peak (run [a] (fun x => f x - f 0)) - peak (fun x => f x - f 0) = _
  simp_rw [sub_eq_add_neg]
  rw [run_shift hw,shift_peak,shift_peak,← sub_eq_add_neg,add_sub_add_right_eq_sub]
  rfl

lemma delta_meas (i : ℕ) : Measurable (delta (L := L) i) := by
  have ml : Measurable (fun p : Surface L × Letter L => launch p.1 p.2) :=
    measurable_from_prod_countable_left (fun a => launch_meas a)
  have mp : Measurable (fun p : Surface L × Stream L => (evolve i p,p.2 i)) :=
    (evolve_meas i).prodMk measurable_snd.eval
  unfold delta bump
  exact (measurable_peak.comp (ml.comp mp)).sub (measurable_peak.comp (evolve_meas i))

lemma peakSum_eq (p : Surface L × Stream L) (n : ℕ) (hw : Fits ((List.range n).map p.2)) :
    peakSum n p = peak (run ((List.range n).map p.2) p.1) - peak p.1 := by
  induction n with
  | zero => simp [peakSum,run]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton] at hw ⊢
    obtain ⟨hf,ha⟩ := fits_snoc hw
    rw [run_snoc,show peakSum (n+1) p = peakSum n p + delta n p by
      simp only [peakSum,Finset.sum_range_succ,Pi.add_apply],ih hf,delta,evolve,bump_relative ha,bump]
    ring

end TetrominoDeposition.Ring
