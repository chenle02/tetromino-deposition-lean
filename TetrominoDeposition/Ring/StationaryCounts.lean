/-
Le Chen. Successive times in the stationary process. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.StationaryStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

def stepStream (p : Surface L × Stream L) := (evolve 1 p, later 1 p.2)

lemma step_preserving (hs : Stationary μ π) :
    MeasurePreserving stepStream (π.prod (streamLaw L μ)) (π.prod (streamLaw L μ)) := by
  have : IsProbabilityMeasure π := hs.1.1
  have hm : MeasurePreserving relativeStep (π.prod (letterLaw L μ)) π :=
    ⟨relativeStep_meas,(count_one μ π).symm.trans hs.2⟩
  have ha := MeasurePreserving.symm _ (measurePreserving_prodAssoc π (letterLaw L μ) (streamLaw L μ))
  have hh := (hm.prod (MeasurePreserving.id (streamLaw L μ))).comp
    (ha.comp ((MeasurePreserving.id π).prod (split_preserving L μ)))
  change MeasurePreserving (fun p : Surface L × Stream L =>
    (relativeStep (p.1,p.2 0),later 1 p.2)) _ _
  exact hh

omit [NeZero L] in
lemma evolve_step (p : Surface L × Stream L) (n : ℕ)
    (hw : Fits ((List.range n).map (later 1 p.2))) :
    evolve (n+1) p = evolve n (stepStream p) := by
  change relative (run ((List.range (n+1)).map p.2) p.1) =
    relative (run ((List.range n).map (later 1 p.2)) (relative (launch p.1 (p.2 0))))
  rw [prefix_cut p.2 (Nat.succ_pos n),Nat.succ_sub_succ_eq_sub,Nat.sub_zero,run_append,relative_run hw]
  rfl

lemma Stationary.shift (ha : Admissible L μ) (hs : Stationary μ π) (n : ℕ) :
    MeasurePreserving (fun p : Surface L × Stream L => (evolve n p, later n p.2))
      (π.prod (streamLaw L μ)) (π.prod (streamLaw L μ)) := by
  have : IsProbabilityMeasure π := hs.1.1
  let Q := π.prod (streamLaw L μ)
  let X (n : ℕ) := fun p : Surface L × Stream L => (evolve n p, later n p.2)
  have mx (n : ℕ) : Measurable (X n) :=
    (evolve_meas n).prodMk ((later_preserving L μ n).measurable.comp measurable_snd)
  change MeasurePreserving (X n) Q Q
  induction n with
  | zero =>
    refine ⟨mx _,((HasLaw.id (μ := Q)).congr ?_).map_eq⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs.1.2] with p hp
    apply Prod.ext
    · change relative p.1 = p.1
      funext x
      exact (congrArg (p.1 x - ·) hp).trans (sub_zero _)
    · change later 0 p.2 = p.2
      simp [later,funext_iff]
  | succ n ih =>
    refine ⟨mx _,((ih.comp (step_preserving hs)).hasLaw.congr ?_).map_eq⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (((stream_iid L μ).later 1).fits_ae ha)] with p hp
    refine Prod.ext (evolve_step p n (hp n)) ?_
    change later (n+1) p.2 = later n (later 1 p.2)
    funext i
    exact congrArg p.2 (show n+1+i = 1+(n+i) by omega)

lemma Stationary.count (ha : Admissible L μ) (hs : Stationary μ π) (n : ℕ) :
    countTransition μ n π = π :=
  (measurePreserving_fst.comp (hs.shift ha n)).map_eq

end TetrominoDeposition.Ring
