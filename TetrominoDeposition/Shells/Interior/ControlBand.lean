/-
Le Chen. Use one event simultaneously for both bands and all endpoint pairs. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.ControlRange

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data RangeCost slab)
open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

lemma band_control (D : Data Ω) (hp : PairControl D.law D.read D.S D.v)
    (K δ : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real {ω | ¬ Controlled a t y (K*D.W t) (D.B t) D.v (C*D.B t)
        (siteWindow y (C*D.W t)) (D.read ω)} ≤ δ := by
  obtain ⟨C,hC,h⟩ := hp K hK δ hδ
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hu ht a y
  refine le_trans ?_ (hu a y)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad
  by_contra hg
  apply hbad
  intro p hp'
  have hr : RangeCost D.S D.v (t/8) C p := by
    by_contra hn
    exact hg ⟨p,hp',hn⟩
  have hs : slab a t (D.read ω) p := by
    obtain ⟨_,_,_,⟨_,_,_,hscore,_⟩,_⟩ := hp'
    exact hscore.1
  have hx := D.cut _ hω.1
  have hw := control_range hx ht hs hp'.1 hr
  have hd : C*D.B (t/8) ≤ (C+K)*D.B t :=
    mul_le_mul (by linarith) (D.physical.mono (show 0 < t/8 by linarith) ht (by linarith))
      (D.physical.pos _ (by linarith)).le (by linarith)
  have hv (s) (hh : Slice a t s (t/8)) :
      BoxCrossing D.v s (s+t/8) ((C+K)*D.B t) (siteWindow y ((C+K)*D.W t)) (D.read ω)
        (cylPiece s (t/8) p) := by
    obtain ⟨⟨hf,hc⟩,hf'⟩ := control_box hx hs hh hw hr
    exact ⟨⟨hf,hc.trans hd⟩,hf'⟩
  exact ⟨hw,hv _ (by constructor <;> linarith only [ht]),
    hv _ (by constructor <;> linarith only [ht])⟩

end TetrominoDeposition.Shells.Interior
