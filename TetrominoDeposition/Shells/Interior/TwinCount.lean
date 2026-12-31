/-
Le Chen. The simultaneous record estimate after summing the initial bins. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinCode
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_count {U : ℝ} (hu : 0 < U) :
    ∃ p : ℝ, 0 < p ∧ ∀ {a t : ℝ}, 0 < t → ∀ E, TwinTrials D a t p E →
    ∀ (m : ℕ) (I : Finset ℤ),
      (D.μ.prod D.μ).real {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ≤
        I.card * Real.exp (-(m:ℝ)) := by
  obtain ⟨r,hr,hr',hw⟩ := twin_weight hu
  refine ⟨(r/2)^2,by positivity,?_⟩
  intro a t ht E he m I
  let Codes := {d : Fin m → ℤ // ∑ j, |(d j:ℝ)| ≤ U*m}
  let F (i : ℤ) (d : Codes) := twinFrequent E m (twinRead i d.val)
  have hf (i : ℤ) : (D.μ.prod D.μ).real (⋃ d, F i d) ≤ Real.exp (-(m:ℝ)) := by
    refine twin_union (F i) (Real.exp_pos _).le fun s => ?_
    let e : Codes ↪ (Fin m → ℤ) := ⟨Subtype.val,Subtype.val_injective⟩
    have hs : ∀ d ∈ s.map e, ∑ j, |(d j:ℝ)| ≤ U*m := by
      intro d hd
      obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hd
      exact c.property
    have hh := hw m _ hs
    rw [Finset.sum_map] at hh
    exact (Finset.sum_le_sum fun d _ =>
      twin_frequent D ht hr hr' he (twinRead i d.val) m).trans hh
  have hs : {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ⊆ ⋃ i ∈ I, ⋃ d, F i d := by
    rintro Z ⟨b,hi,hv,J,hJ,hc,hj⟩
    let d : Codes := ⟨twinCode m b,(twinCode_variation m b).trans_le hv⟩
    refine mem_iUnion₂.mpr ⟨_,hi,mem_iUnion.mpr ⟨d,J,hJ,hc,fun j h => ?_⟩⟩
    change Z ∈ E j (twinRead (b 0) (twinCode m b) j)
    rw [twinRead_code m b (Finset.mem_range.mp (hJ h))]
    exact hj j h
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I (fun i => ⋃ d, F i d)).trans
      ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul]

end TetrominoDeposition.Shells.Interior
