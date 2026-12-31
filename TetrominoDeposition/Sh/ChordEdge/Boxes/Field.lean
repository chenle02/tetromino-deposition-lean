/-
Le Chen. P:sh-chord B1. Time and space transport of a box observable. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Read

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable {m : ℕ} {a : ℝ} {F : ℤ → ℤ → ℝ}

/-- All these observables use one measurable lift of the original clocks and marks. -/
def field (g : Ω → Film) (t : Time) (m : ℕ) (a : ℝ) (F : ℤ → ℤ → ℝ)
    (z : ℤ) (ω : Ω) := read t m a F z (early t (g ω))

lemma field_meas (hg : Measurable g) : Measurable (field g t m a F z) :=
  (read_meas _ _ _ _ _).comp ((early_meas _).comp hg)

lemma read_law (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (i : ℕ) (z z' : ℤ) :
    IdentDistrib (fun ω => read t m a F z (excerpt (cut t i) t (g ω)))
      (field g t m a F z') P P := by
  refine ⟨((read_meas _ _ _ _ _).comp
    ((excerpt_meas _ _).comp hg.measurable)).aemeasurable,
    (field_meas hg.measurable).aemeasurable,?_⟩
  have hl := fam_map hc hg (read_meas t m a F) (fun _ hf => read_roll hf)
  have he : field g t m a F z' =
      fun ω => read t m a F z' (excerpt (cut t 0) t (g ω)) := by
    funext ω
    rw [excerpt_zero]
    rfl
  rw [he,hl z' z i,hl z' z' 0]

lemma field_law (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (z z' : ℤ) : IdentDistrib (field g t m a F z) (field g t m a F z') P P := by
  simpa only [excerpt_zero] using! read_law (m:=m) (a:=a) (F:=F) (t:=t) hc hg 0 z z'

lemma on_model (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) :
    ∀ᵐ ω ∂P, readyFilm (g ω) ∧ frames (g ω) = N ω ∧ labels (g ω) = B ω := by
  filter_upwards [hg.quasiMeasurePreserving.ae (film_ready hc),he] with ω hω ht
  exact ⟨hω,congrArg Prod.fst ht,congrArg Prod.snd ht⟩

/-- On the original record, one option is the cutoff and every other
option is an attained passage at an output in the closed interval. -/
lemma field_spec (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (t : Time) (m : ℕ) (a : ℝ)
    (F : ℤ → ℤ → ℝ) (z : ℤ) :
    ∀ᵐ ω ∂P, IsGreatest (insert a {w | ∃ y ∈ Icc z (z + (m : ℤ)), ∃ x q : ℤ,
      passage (N ω) (B ω) 0 t x y = ↑q ∧ w = F (x-y) q}) (field g t m a F z ω) := by
  filter_upwards [on_model hc hg he] with ω hω
  have hr := read_initial (t:=t) (m:=m) (a:=a) (F:=F) (z:=z) hω.1
  simpa only [field,options,hω.2.1,hω.2.2,zero_add] using hr

end TetrominoDeposition.Sh.ChordEdge.Boxes
