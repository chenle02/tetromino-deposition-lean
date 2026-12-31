/- Le Chen. Probability bookkeeping from Goe/StationaryBStarts, specialized here to the
independent walk and fair array. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Interfaces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

/-- The error budget uses outer measure, including for predicates on clocks. -/
def Likely {W : Type} [MeasurableSpace W] (μ : Measure W) (δ : ℝ) (p : W → Prop) : Prop :=
  μ.real {w | ¬ p w} ≤ δ

namespace Likely
variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]
  {μ : Measure W} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]
  {δ ε : ℝ} {p q : W → Prop}

lemma and (hp : Likely μ δ p) (hq : Likely μ ε q) : Likely μ (δ + ε) (fun w => p w ∧ q w) := by
  apply le_trans _ (add_le_add hp hq)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  exact fun w hw => not_and_or.mp hw

lemma mono (hp : Likely μ δ p) (h : ∀ w, p w → q w) : Likely μ δ q :=
  le_trans (measureReal_mono (s₂ := {w | ¬ p w}) (fun w hw hh => hw (h w hh))) hp

omit [IsProbabilityMeasure μ] in
lemma enlarge (hp : Likely μ δ p) (h : δ ≤ ε) : Likely μ ε p := le_trans hp h

omit [IsProbabilityMeasure ν] in
lemma pull {f : U → W} (hp : Likely μ δ p) (hf : HasLaw f μ ν) :
    Likely ν δ (fun w => p (f w)) := by
  have he := Measure.le_map_apply hf.aemeasurable {w | ¬ p w}
  rw [hf.map_eq] at he
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) he) hp

lemma all (J : Finset ℝ) (f : ℝ → W → Prop)
    (hs : ∀ y ∈ J, Likely μ δ (f y)) :
    Likely μ (J.card * δ) (fun w => ∀ y ∈ J, f y w) := by
  have h := measureReal_biUnion_finset_le (μ := μ) J (fun y => {w | ¬ f y w})
  refine (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h).trans ((Finset.sum_le_sum hs).trans ?_)
  · intro w hw
    simp only [mem_ofPred_eq, not_forall] at hw
    obtain ⟨y, hy⟩ := hw
    obtain ⟨h1,h2⟩ := hy
    exact mem_iUnion₂.mpr ⟨y, h1, h2⟩
  · simp

end Likely

lemma likely_of {T : Type} [MeasurableSpace T] {μ : Measure T} {A : T → Prop} {δ : ℝ}
    (hd : 0 < δ) (h : μ {t | ¬ A t} ≤ ENNReal.ofReal δ) : Likely μ δ A := by
  simpa only [Likely,measureReal_def,ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

lemma often_small {T : Type} [MeasurableSpace T] {μ : Measure T} {A : ℕ → T → Prop} {δ : ℝ}
    (hd : 0 < δ) (h : Tendsto (fun m => μ {t | ¬ A m t}) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Likely μ δ (A m) := by
  filter_upwards [h.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hd))] with m hm
  exact likely_of hd hm

end TetrominoDeposition.Goe.Geo.Tilt
