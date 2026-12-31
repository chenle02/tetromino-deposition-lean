/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Bound the outer probability by lifting
a cylinder to the pair of moved clock samples. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofShift
public import TetrominoDeposition.Sh.UprightMassProofMeet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

/-- Use a cylinder over the original sample, so that its outer measure
is unchanged. Neither the failure event nor the slab test needs to be
measurable. -/
lemma project_failure {A : Set Ω} {E : Cell.AxisZ → Prop} {δ : ℝ}
    (hN : Clocks P N) (hT : Trace.FailureAtMost.{u} δ E)
    (h : ∀ ω ∈ A, good (N ω) → ∀ Y, Moves (N ω) H Y → ¬ E Y) : P.real A ≤ δ := by
  obtain ⟨R,hR,ha⟩ := shift hN H
  let Q := P.prod P
  let f := Cell.stored R (fun _ => full)
  let F := Prod.map f f
  have ht : (Q.prod Q).real {w | ¬ E (F w)} ≤ δ := hT _ Q R hR
  have he : P.real A = (Q.prod Q).real ((univ ×ˢ A) ×ˢ univ) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      show Q (univ ×ˢ A) = P A by rw [show Q = P.prod P from rfl,Measure.prod_prod,
        measure_univ,one_mul]]
  rw [he]
  refine le_trans ?_ ht
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  obtain ⟨G,hG⟩ := Bar.exists_goodSet hN 0
  have hg : ∀ᵐ w ∂Q, good (N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hG.2.1.mono hG.2.2.1)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae (hg.and ha)] with w hw
  exact fun hx => h _ hx.1.2 hw.1 _ (hw.2 (f w.2))

lemma failure (U : UprightPaths.{u}) (strict : Witness.Strict)
    (hN : Clocks P N) (hh : 0 < (d.H:ℝ)) (hw : ∀ i, d.starts i → i ∈ siteWindow 0 W)
    (hleft : ∀ i, d.list.site i < d.list.j) (hs : 5*Real.log (2+d.n)^P₅+5 ≤ β)
    {A B c : ℝ} {G : Set Counts}
    (hg : ∀ m, good m → m ∈ G → d.Simultaneous m C₅ P₅ D₀)
    (hG : P.real {ω | N ω ∉ G} ≤ A*d.n^(-c))
    (hT : Trace.FailureAtMost.{u} (B*d.n^(-c)) (Trace.Together d.H W β)) :
    P.real {ω | ¬ d.LateSuccess (N ω)} ≤ (A+B)*d.n^(-c) := by
  let Z := {ω | N ω ∈ G ∧ ¬ d.LateSuccess (N ω)}
  have hb : P.real Z ≤ B*d.n^(-c) :=
    project_failure hN hT fun ω hz hm Y h ht =>
      hz.2 (success U strict hm h hh ht hw hleft hs (hg _ hm hz.1))
  rw [add_mul]
  refine le_trans (measureReal_mono (s₂ := {ω | N ω ∉ G} ∪ Z) ?_)
    ((measureReal_union_le _ _).trans (add_le_add hG hb))
  intro ω hω
  exact or_iff_not_imp_left.mpr fun hh' => ⟨not_not.mp hh',hω⟩

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
