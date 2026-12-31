/- Le Chen. V.2. Independence in reverse physical order. Adapt the slab split of
Sh.Anchor.sequence_indep and Sh.Anchor.anchorRestart in Sh/AnchorLawsProof.lean to a finite
list. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.AnchorLawsProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m : ℕ} {r : ℝ}

lemma panel_meas (a r : ℝ) : Measurable (panel a r) := by
  unfold panel
  fun_prop

/-- At the lower physical endpoint of panel k, all later indices read the past.
The single panel k reads only the fresh increments. -/
lemma panels (h : Clocks P N) (a : ℝ) (hr : 0 < r) :
    iIndepFun (fun i : Fin m => fun ω => panel (a+i.val*r) r (N ω)) P := by
  let b (i : Fin m) := a+i.val*r
  let f (i : Fin m) (ω : Ω) := panel (b i) r (N ω)
  change iIndepFun f P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert k I hk ih =>
    intro A hA
    let t := (-(b k+r)).toNNReal
    let s := (-b k).toNNReal
    have hts : t ≤ s := Real.toNNReal_mono (by linarith)
    have hkI : k ∉ I := fun hi => (hk k hi).false
    have hA' : ∀ i ∈ I, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    let B := ⋂ i ∈ I, panel (b i) r ⁻¹' A i
    have hB : MeasurableSet B := MeasurableSet.biInter I.countable_toSet fun i hi =>
      (hA' i hi).preimage (panel_meas _ _)
    have e : ⋂ i ∈ I, f i ⁻¹' A i = (fun ω => cutCounts t (N ω)) ⁻¹' B := by
      ext ω
      simp only [B,f,mem_iInter,mem_preimage]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have he : (-b i).toNNReal ≤ t := by
        have hv : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt (hk i hi)
        apply Real.toNNReal_mono
        unfold b
        linarith [mul_le_mul_of_nonneg_right hv hr.le]
      have eq : panel (b i) r (cutCounts t (N ω)) = panel (b i) r (N ω) :=
        slab_slab (Real.toNNReal_mono (by linarith : -(b i+r) ≤ -b i)) he
      rw [eq]
    have ek : f k = cutCounts (s-t) ∘ (fun ω => Cell.elapsed t (N ω)) :=
      funext fun _ => slab_cut hts
    rw [Finset.set_biInter_insert,Finset.prod_insert hkI,← ih hA',inter_comm,e,ek,
      Set.preimage_comp,(cut_same h t).1.measure_inter_preimage_eq_mul _ _ hB
      ((hA k (Finset.mem_insert_self k I)).preimage (cutCounts_meas _)),mul_comm]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly
