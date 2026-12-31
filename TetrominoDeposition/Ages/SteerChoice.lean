/-
Le Chen. Moving a fresh start selection and bounding its loss. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerPass
public import TetrominoDeposition.Ages.PickedCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {u a s B D w k K z : ℝ} {f : ClockField → ℤ}

def chosen (X : Diagram Ω) (f : ClockField → ℤ) (a s : ℝ) :=
  f ∘ X.shiftedRecord a s 0

lemma chosen_law (hk : X.KernelInput) (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f) :
    IdentDistrib (X.chosen f a s) (f ∘ X.record s) X.law X.law :=
  (hk.2.1 a ha s hs 0).comp hf

lemma chosen_reads (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a)
    (hf : Measurable f) (s : ℝ) (i : ℤ) :
    X.Reads (X.future a) {ω | X.chosen f a s ω = i} := by
  obtain ⟨F,hF,he⟩ := X.future_sees h hk ha le_rfl s
  refine ⟨_,(hf.comp hF) (measurableSet_singleton i),?_⟩
  filter_upwards [he] with ω hω
  have hpiece : X.shiftedRecord a s 0 ω = F (X.future a ω) := by
    rw [← show X.piece a s ω = F (X.future a ω) from hω]
    funext b
    simp only [shiftedRecord,add_zero,Prod.mk.eta]
  simp only [chosen,comp_apply,hpiece,mem_preimage,mem_singleton_iff]

lemma chosen_loss (hk : X.KernelInput) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hf : Measurable f) (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hz : 1 ≤ z) :
    X.law.real {ω | ω ∉ X.success a s u (z*D) (X.chosen f a s ω) 0} ≤
      K * Real.exp (-k*z) := by
  have hr : AEMeasurable (X.shiftedRecord a s 0) X.law :=
    (hk.2.1 a ha s hs 0).aemeasurable_fst
  let aux (b : ℝ) : Prop := s*X.speed u-z*D ≤ b
  obtain ⟨U,hm,hr',_⟩ := paired_test hk ha hs u f hf 0 aux
  have hm' : NullMeasurableSet {ω | ω ∈ X.success a s u (z*D) (X.chosen f a s ω) 0} X.law := by
    apply (hr.nullMeasurableSet_preimage hm).congr
    simpa only [success,chosen,mem_ofPred_eq,comp_apply,add_zero] using hr'.symm
  have hm₀ : NullMeasurableSet {ω | ω ∈ X.success 0 s u (z*D) (f (X.record s ω)) 0} X.law := by
    have hd := (hk.2.1 a ha s hs 0).aemeasurable_snd
    obtain ⟨U₀,hU₀,_,he⟩ := paired_test hk ha hs u f hf 0 aux
    apply (hd.nullMeasurableSet_preimage hU₀).congr
    filter_upwards [initial_record hk s,he] with ω he' hω
    simp only [mem_preimage,he'] at hω
    exact hω.symm
  change X.law.real {ω | ω ∈ X.success a s u (z*D) (X.chosen f a s ω) 0}ᶜ ≤ _
  have h₁ : X.law.real {ω | ω ∈ X.success a s u (z*D) (X.chosen f a s ω) 0} =
      X.law.real {ω | ω ∈ X.success 0 s u (z*D) (f (X.record s ω)) 0} := by
    simpa only [success,chosen,mem_ofPred_eq,comp_apply,add_zero] using slab_select_law hk ha hs u f hf 0 aux
  rw [probReal_compl_eq_one_sub₀ hm',h₁,← probReal_compl_eq_one_sub₀ hm₀]
  refine le_trans ?_ ((le_add_of_nonneg_left measureReal_nonneg).trans (hg.2.2 z hz))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg.2.1] with ω hω hn
  obtain ⟨q,hq⟩ := hω
  exact ⟨q,hq,by linarith only [lt_of_not_ge (show ¬ s*X.speed u-z*D ≤ q from
    fun hq' => hn ⟨q,hq,hq'⟩)]⟩

end Diagram

end TetrominoDeposition.Ages
