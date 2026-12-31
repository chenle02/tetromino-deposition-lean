/-
Le Chen. Detecting the first shortfall from the suffix record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxTail
public import TetrominoDeposition.Ages.FirstOn
public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → ClockField}
  {e p : ℝ} {G : Finset ℝ}

lemma lowAt_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (u B : ℝ) (y : ℤ) : X.Reads Y (X.lowAt e u B y p) := by
  have ht := hs.score hk (sub_nonneg.mpr hp.2) hp.1 u y
    (fun b => -B ≤ b - p*X.speed u)
    (fun _ _ h h' => h'.trans (sub_le_sub h le_rfl))
  refine ht.compl.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [lowAt,mem_ofPred_eq,mem_compl_iff,not_le]

lemma firstLow_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u B : ℝ) (y : ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.lowAt e u B y q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  exact lowAt_reads (X.future_sees h hk ht hle q) hk (hg q q.property) u B y

end TetrominoDeposition.Ages.Diagram
