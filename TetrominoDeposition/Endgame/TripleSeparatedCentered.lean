/-
Le Chen. Translate the entire confined gain to the origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedStationary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {data : LocalData Ω} {α : unitInterval} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {D : ℝ≥0}

lemma read_rebased (hc : MarkedClocks α P data.N data.A) (s : Time) (k : ℕ) (d : ℤ) :
    (readGain data.v s 0 k ∘ rebase data d) =ᵐ[P.prod ν] confined data s d k := by
  let data' : LocalData Ω := { data with
    N := fun ω => shift d (data.N ω)
    A := fun ω => data.A ω ∘ Cell.bitShift d }
  have hg := good_pair (D := data') (Cell.shifted_inputs hc d) ν
  filter_upwards [hg] with w hn
  have hb : bondsOn (k : ℝ) 0 (rebase data d w).2 (shift d w.2) := by
    intro i _ _
    change w.2 (i+d+1) - w.2 (i+d) = w.2 (i+1+d) - w.2 (i+d)
    rw [show i+d+1 = i+1+d by omega]
  have h := pathReader_eq (s := s) (b := data.A w.1 ∘ Cell.bitShift d)
    (n := shift d (data.N w.1)) hn (Nat.cast_nonneg k) (rebase data d w)
    (fun i _ => ⟨rfl, fun _ => rfl⟩) hb
  change pathReader s 0 k (rebase data d w) - (s : ℝ) * data.v = _
  rw [h, move_limited, show shift d w.2 0 = w.2 d by simp [shift]]
  unfold confined LocalData.gain LocalData.loss
  ring

lemma confined_law (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D)
    (s : Time) (k : ℕ) (d e : ℤ) :
    IdentDistrib (confined data s d k) (confined data s e k) (P.prod ν) (P.prod ν) := by
  have h := (rebase_law hc hw d e).comp (readGain_meas data.v s 0 k)
  have hd := IdentDistrib.of_ae_eq h.aemeasurable_fst (read_rebased hc s k d)
  have he := IdentDistrib.of_ae_eq h.aemeasurable_snd (read_rebased hc s k e)
  exact hd.symm.trans (h.trans he)

end TetrominoDeposition.Endgame.Triple.Separation
