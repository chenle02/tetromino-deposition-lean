/-
Le Chen. Reading the guarded penalty and the first crossing of either slope. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridTest
public import TetrominoDeposition.Ages.ReadGuard

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {e : ℝ} {G : Finset ℝ}

lemma safeExcess_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u l ξ B z : ℝ) (F : Finset ℤ) :
    X.Reads (X.past e) (X.safeExcess e u l ξ B z G F) := by
  unfold safeExcess
  refine reads_bex fun p hp => reads_bex fun y _ => ?_
  have hguard : X.Reads (X.past e) {ω | X.guarded e u l ξ B G y ω} :=
    (guard_reads h hk hg (u+l) (X.speed u+l*ξ) B y).inter
      (guard_reads h hk hg (u-l) (X.speed u-l*ξ) B y)
  have ht := hg p hp
  have hs := X.past_sees h (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel e p).le
  rw [ofPred_and]
  refine hguard.inter (reads_exists fun x => ?_)
  exact hs.test hk (sub_nonneg.mpr ht.2) ht.1 u x y
    (fun q => z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|)

lemma firstCross_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u l ξ B : ℝ) (F : Finset ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.crossAt e u l ξ B F q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  have hs := X.future_sees h hk ht hle q
  have he := hg q q.property
  exact (highAt_reads hs hk he (u+l) (X.speed u+l*ξ) (5*B) F).union
    (highAt_reads hs hk he (u-l) (X.speed u-l*ξ) (5*B) F)

end TetrominoDeposition.Ages.Diagram
