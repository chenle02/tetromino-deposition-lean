/-
Le Chen. Compare a stopped prefix with the terminal excess. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixStopGrid
public import TetrominoDeposition.Ages.TransferSelect
public import TetrominoDeposition.Ages.SteerPass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {s t T A B : ℝ} {F : Finset ℤ} {y : ℤ}

lemma prefix_site_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : 0 ≤ s) (ht : s ≤ t) (A : ℝ) (i : ℤ) :
    X.Reads (X.past t) {ω | A < X.score 0 s 0 i ω - s*X.speed 0} :=
  (X.past_sees h le_rfl hs ((zero_add s).le.trans ht)).score hk le_rfl hs 0 i
    (fun q => A < q-s*X.speed 0) (fun _ _ hq he => he.trans_le (sub_le_sub hq le_rfl))

lemma prefixAt_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : 0 ≤ s) (ht : s ≤ t) (A : ℝ) (F : Finset ℤ) :
    X.Reads (X.past t) (X.prefixAt A F s) :=
  reads_bex fun i _ => prefix_site_reads h hk hs ht A i

/-- The event R can contain all earlier negative tests. Select a
qualifying site in a fixed order using only clocks up to the cut. -/
lemma prefix_stop_cut (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : 0 ≤ s) (ht : s ≤ T) {R : Set Ω} (hr : X.Reads (X.past s) R)
    (he : R ⊆ X.prefixAt A F s)
    (hp : ∀ i ∈ F, 1/2 ≤ X.law.real (X.success s (T-s) 0 B i y)) :
    X.law.real R * (1/2) ≤
      X.law.real (R ∩ {ω | A-B < X.score 0 T 0 y ω - T*X.speed 0}) := by
  let U := fun i => R ∩ {ω | A < X.score 0 s 0 i ω - s*X.speed 0}
  have hu (i : ℤ) : X.Reads (X.past s) (U i) :=
    hr.inter (prefix_site_reads h hk hs le_rfl A i)
  have hv (i : ℤ) : X.Reads (X.future s) (X.success s (T-s) 0 B i y) :=
    (X.future_sees h hk hs le_rfl _).test hk hs (sub_nonneg.mpr ht) 0 i y _
  have heq : R = {ω | ∃ i ∈ F, ω ∈ U i} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨i,hi,hx⟩ := he hw
      exact ⟨i,hi,hw,hx⟩
    · rintro ⟨_,_,hw,_⟩
      exact hw
  refine le_trans (congrArg (fun E => X.law.real E * (1/2)) heq).le
    (transfer_select h s F hu hv hp ?_)
  filter_upwards [hk.1] with ω hω i hi hq
  obtain ⟨q,hq,hb⟩ := hq
  have hx : A < X.score 0 s 0 i ω - s*X.speed 0 := hi.2
  refine ⟨hi.1,?_⟩
  change A-B < X.score 0 T 0 y ω - T*X.speed 0
  linarith only [prefix_join hω.1 hω.2 hs ht hq,hb,hx]

end TetrominoDeposition.Ages.Diagram
