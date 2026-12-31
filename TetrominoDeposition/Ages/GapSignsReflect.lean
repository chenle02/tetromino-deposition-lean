/-
Le Chen. Spatial reflection of the entire pair test, using the exact passage probes. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSignsTest
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Signs

def entry (w : Window) (v : Counts × Marks) (x y k : ℤ) :=
  probe w x y k v ∧ ¬probe w x y (k+1) v

lemma entry_meas (w : Window) (x y k : ℤ) :
    MeasurableSet {v | entry w v x y k} :=
  (probe_meas w x y k).inter (probe_meas w x y (k+1)).compl

lemma entry_reflect {n : Counts} {B : Bits} (w : Window) (hn : good n)
    (hr : good (reflectCounts n)) (x y k : ℤ) :
    entry w (reflectCounts n,marks (reflectBits B)) x y k ↔ entry w (n,marks B) (-x) (-y) k := by
  unfold entry
  rw [exact_probe hn,exact_probe hr,reflect_passage]

lemma passes_reflect {n : Counts} {B : Bits} (w : Window) (hn : good n)
    (hr : good (reflectCounts n)) (W d r : ℝ) (f : ℝ → ℝ) :
    passes W d r f false (entry w (n,marks B)) ↔
      passes W d r f true (entry w (reflectCounts n,marks (reflectBits B))) := by
  constructor
  · exact passes_neg (pos:=false) (entry_reflect w hn hr)
  · apply passes_neg (pos:=true)
    intro x y k
    simpa only [neg_neg] using (entry_reflect (B:=B) w hn hr (-x) (-y) k).symm

variable {Ω : Type*} [MeasurableSpace Ω]

lemma signed_reflect (X : Diagram Ω) (a t W : ℝ) (f : ℝ → ℝ) :
    X.law.real (signed X a t W f false) = X.law.real (signed X a t W f true) := by
  let H := fun v : Counts × Bits => (v.1,marks v.2)
  have hm : Measurable H := measurable_fst.prodMk (marks_meas.comp measurable_snd)
  let U := {g | passes W X.d (X.drift*t) f true (entry (X.slab a t) g)}
  have hU : MeasurableSet U := passes_meas (entry_meas _) _ _ _ _ _
  let Z := fun ω => (X.N ω,X.B ω)
  let Z' := fun ω => (reflectCounts (X.N ω),reflectBits (X.B ω))
  have h₁ : signed X a t W f false =ᵐ[X.law] (H ∘ Z') ⁻¹' U := by
    filter_upwards [search_event X.clocks.1,search_event (reflect_inputs X.clocks).1] with ω hn hr
    have he (x y k : ℤ) : entry (X.slab a t) (H (Z ω)) x y k ↔
        X.slabWeight a t x y ω = ↑k := exact_probe hn.1
    exact (signed_iff he W f false).trans (passes_reflect (B:=X.B ω) _ hn.1 hr.1 _ _ _ _)
  have h₂ : signed X a t W f true =ᵐ[X.law] (H ∘ Z) ⁻¹' U := by
    filter_upwards [search_event X.clocks.1] with ω hn
    have he (x y k : ℤ) : entry (X.slab a t) (H (Z ω)) x y k ↔
        X.slabWeight a t x y ω = ↑k := exact_probe hn.1
    exact signed_iff he W f true
  unfold Measure.real
  rw [measure_congr h₁,measure_congr h₂]
  exact congrArg ENNReal.toReal (((spatial_record_law X.clocks).comp hm).measure_mem_eq hU)

end Signs

end TetrominoDeposition.Ages.Diagram
