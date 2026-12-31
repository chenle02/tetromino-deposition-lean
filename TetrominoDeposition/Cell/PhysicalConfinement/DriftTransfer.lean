/-
Le Chen. Transfer the flat field and its oscillation to a shifted slab. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftStats
public import TetrominoDeposition.Cell.PhysicalExcess.GridSignal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

open Gaussian Endgame

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {t w : Time} {j : ℤ}
  {v₀ b c L C : ℝ}

def slabFlat (N : Ω → Counts) (M : Ω → Bits) (w t : Time) (ω : Ω) (j : ℤ) : ℝ :=
  (laterScores w (sampleScores N (marks ∘ M) ω) j (initialWindow t) .output 0).1

def slabZ (N : Ω → Counts) (M : Ω → Bits) (w t : Time) (v₀ b : ℝ) (j : ℤ) (ω : Ω) : ℝ :=
  (slabFlat N M w t ω j - (t:ℝ)*v₀) / b

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}

lemma slab_stats (hm : MarkedClocks α P N M)
    (h : FlatStats P (flatOrigin N M t v₀ b) c L) :
    FlatStats P (slabZ N M w t v₀ b j) c L := by
  have hs := ((field_split (cell_inputs hm) w).2.comp (observe_meas .output 0 t j).fst).trans
    (same_score (cell_inputs hm) .output 0 t j)
  have hz : IdentDistrib (slabZ N M w t v₀ b j) (flatOrigin N M t v₀ b) P P :=
    hs.comp (show Measurable (fun x : ℝ => (x - (t:ℝ)*v₀)/b) by fun_prop)
  have hn := hz.comp (show Measurable (fun x : ℝ => max (-x) 0) by fun_prop)
  have h2 := hz.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
  obtain ⟨hi,hu,hl,hj,hv⟩ := h
  exact ⟨hz.integrable_iff.mpr hi,hz.integral_eq.trans_le hu,
    hl.trans_eq hn.integral_eq.symm,h2.integrable_iff.mpr hj,h2.integral_eq.trans_le hv⟩

lemma osc_read (n : ℕ) (j : ℤ) : Measurable (fun X => |oscillation n j X|) := by
  refine continuous_abs.measurable.comp (show Measurable (oscillation n j) from ?_)
  have hn : (radius n).Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hh := Finset.measurable_sup' hn
    (f := fun i (X : Profile ℝ) => |X (j+i) - X j|) (fun _ _ => by fun_prop)
  convert hh using 1
  funext X
  exact (Finset.sup'_apply hn (fun i (Y : Profile ℝ) => |Y (j+i) - Y j|) X).symm

lemma slab_osc (hm : MarkedClocks α P N M) {n : ℕ}
    (ho : Moment P (fun ω => oscillation n j (PhysicalExcess.gridFlat N M t ω))
      1 C (Real.sqrt n)) :
    Integrable (fun ω => |oscillation n j (slabFlat N M w t ω)|) P ∧
    (∫ ω, |oscillation n j (slabFlat N M w t ω)| ∂P) ≤ C * Real.sqrt n := by
  have hread : Measurable (fun X : ScoreField => fun i => (observe .output 0 t i X).1) :=
    Measurable.of_eval fun i => (observe_meas .output 0 t i).fst
  have hid := ((field_split (cell_inputs hm) w).2.comp hread).comp (osc_read n j)
  obtain ⟨_,hi,hu⟩ := ho
  simp only [Real.rpow_one] at hi hu
  exact ⟨hid.integrable_iff.mpr hi,hid.integral_eq.trans_le hu⟩

end TetrominoDeposition.Cell.PhysicalConfinement
