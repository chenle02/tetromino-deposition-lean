/-
Le Chen. The two clock records at a deterministic cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockEvent
public import TetrominoDeposition.Ages.SuffixPersistence
public import TetrominoDeposition.Cell.ColourJumps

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

def past (X : Diagram Ω) (t : ℝ) (ω : Ω) :=
  through (fun _ => X.physical t) (fieldOf (X.N ω) (X.B ω))

def future (X : Diagram Ω) (t : ℝ) (ω : Ω) :=
  restart (fun _ => X.physical t) (fieldOf (X.N ω) (X.B ω))

lemma clock_cut (X : Diagram Ω) (h : LineInput.{v}) (t : ℝ) :
    Measurable (X.past t) ∧ Measurable (X.future t) ∧
      IndepFun (X.past t) (X.future t) X.law := by
  have hf := h.2.2.2.2.2 X.α Ω X.law X.N X.B X.clocks
  obtain ⟨hp,hr,hi,_⟩ := hf.2.2 (fun _ => X.physical t)
  exact ⟨hp.comp hf.1,hr.comp hf.1,hi⟩

def Sees (X : Diagram Ω) (Y : Ω → ClockField) (a p : ℝ) : Prop :=
  ∃ f : ClockField → ClockField, Measurable f ∧ X.piece a p =ᵐ[X.law] f ∘ Y

variable {a p t : ℝ}

lemma past_sees (X : Diagram Ω) (h : LineInput.{v}) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (ht : a+p ≤ t) : X.Sees (X.past t) a p := by
  have hf := (h.2.2.2.2.2 X.α Ω X.law X.N X.B X.clocks).2.2
  refine ⟨_,(hf (fun _ => X.physical p)).1.comp (hf (fun _ => X.physical a)).2.1,?_⟩
  refine Eventually.of_forall fun ω => ?_
  funext b s
  have hm : X.physical a + min s (X.physical p) ≤ X.physical t :=
    (add_le_add le_rfl (min_le_right _ _)).trans
      ((X.physical_add ha hp).symm.le.trans (X.physical_mono ht))
  have ht' := X.physical_mono ((le_add_of_nonneg_right hp).trans ht)
  simp only [piece,past,through,restart,comp_apply,min_eq_left hm,min_eq_left ht']

lemma future_sees (X : Diagram Ω) (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : 0 ≤ t) (ha : t ≤ a) (p : ℝ) : X.Sees (X.future t) a p := by
  have hf := (h.2.2.2.2.2 X.α Ω X.law X.N X.B X.clocks).2.2
  refine ⟨_,(hf (fun _ => X.physical p)).1.comp (hf (fun _ => X.physical (a-t))).2.1,?_⟩
  filter_upwards [hk.1] with ω hω
  funext b s
  have hle := ((decomposition _ hω.1.1 (X.B ω)).2 b.2).1 b.1 |>.2.1 (X.physical_mono ha)
  have he : X.physical t + X.physical (a-t) = X.physical a := by
    rw [← X.physical_add ht (sub_nonneg.mpr ha),add_sub_cancel]
  simp only [piece,future,through,restart,comp_apply,← add_assoc,he,fieldOf]
  omega

end Diagram

end TetrominoDeposition.Ages
