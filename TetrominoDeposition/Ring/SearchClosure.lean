/-
Le Chen. Finite searches and passage composition. Book, Chapters 4 and 6.
-/
module

public import TetrominoDeposition.Ring.Incoming
public import TetrominoDeposition.Ring.Influence
public import TetrominoDeposition.Ring.SearchDepth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

lemma IID.anchors (h : IID P (letterLaw L μ) Z) :
    IID P (uniformOn univ) (fun ω i => (Z ω i).1) := by
  have hf : HasLaw Prod.fst (uniformOn (univ : Set (ZMod L))) (letterLaw L μ) :=
    measurePreserving_fst.hasLaw
  exact ⟨Measurable.of_eval fun _ => h.1.eval.fst,
    h.2.1.comp (fun _ => Prod.fst) (fun _ => measurable_fst),
    fun i => hf.comp (h.2.2 i)⟩

lemma interval_depth [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
    {A : SiteCounts L → ℕ → ZMod L} (h : ClockLaw μ P N B A) : IntervalDepth P N A := by
  obtain ⟨_,_,mk,_,hk,hz,hi,_⟩ := h
  let K := total ∘ (sites L ∘ N)
  let X := A ∘ (sites L ∘ N)
  intro s t hst
  have mf : Measurable (fun z : ℕ → Letter L => fun i => (z i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hm : Measurable (fun k : Time → ℕ => (k s,k t - k s)) :=
    (measurable_pi_apply s).prodMk ((measurable_pi_apply t).sub (measurable_pi_apply s))
  have hind : IndepFun (fun ω => (K ω s,K ω t - K ω s)) X P := hi.comp hm mf
  have he := time_depth hz.anchors (fun ω => K ω s) (fun ω => K ω t - K ω s) mk.eval
    (mk.eval.sub mk.eval) hind (t-s) (hk s t hst)
  rw [NNReal.coe_sub hst] at he
  exact he

theorem ringSearch.{u} : RingSearch.{u} := by
  intro L _
  refine ⟨composition L,search_bounds L,?_⟩
  intro S _ P _
  exact ⟨fun _ h => ⟨count_depth h,time_depth h⟩,fun _ _ _ _ _ h => interval_depth h⟩

end TetrominoDeposition.Ring
