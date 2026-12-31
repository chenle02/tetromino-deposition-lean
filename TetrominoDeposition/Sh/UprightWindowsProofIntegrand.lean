/-
Le Chen. T:sh-order, I12e. Both tie exclusions and the clipped integrand at a relative
price. Adapted from Exchange.WindowsCapped. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofTranslate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry add_lt_iff)

variable {s : System} {L b : ℝ}

lemma integrand_priced (hs : Admissible s) :
    ((data s).prices s.cut.2).indicator ((data s).clipped s.cut.2 L) b =
      priced s L (b - tie s) := by
  set a := level s 0 true with ha
  set j := level s (b - tie s) false with hj
  set M := best s true with hM
  have r0 : (data s).arrival b s.cut.2 =
      entry a j 0 + (M:WithBot ℝ) := by
    have := raw_entry s b (i := 0)
    rwa [zero_add] at this
  have r1 : (data s).arrival b (s.cut.2+1) =
      entry a j 1 + (M:WithBot ℝ) := by
    have := raw_entry s b (i := 1)
    rwa [add_comm 1] at this
  have k0 : (data s).right s.cut.2 + (b:WithBot ℝ) <
      (data s).left s.cut.2 ↔ j 0 < a 0 := by
    rw [← add_lt_iff (x := j 0) M,show j 0 + (M:WithBot ℝ) = _ from level_false s b,
      show a 0 + (M:WithBot ℝ) = _ from level_true s,zero_add]
  have k1 : (data s).left (s.cut.2+1) <
      (data s).right (s.cut.2+1) + (b:WithBot ℝ) ↔
      a 1 < j 1 := by
    rw [← add_lt_iff (x := a 1) M,show j 1 + (M:WithBot ℝ) = _ from level_false s b,
      show a 1 + (M:WithBot ℝ) = _ from level_true s,add_comm 1]
  by_cases hc : j 0 < a 0 ∧ a 1 < j 1
  swap
  · rw [indicator_of_notMem (show b ∉ (data s).prices s.cut.2 from
      fun h => hc ⟨k0.mp h.1,k1.mp h.2.1⟩)]
    have off (d : Bool) : term d L (b - tie s) a j (cont s) = 0 := by
      simp only [term]
      exact ite_eq_right fun h => hc ⟨h.1,h.2.1⟩
    simp only [priced,core,← ha,← hj,off,add_zero,ite_self]
  obtain ⟨c0,c1⟩ := hc
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c0)
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c1)
  have eu : entry a j 0 = (u:WithBot ℝ) := by rw [entry,max_eq_left c0.le,hu]
  have ew : entry a j 1 = (w:WithBot ℝ) := by rw [entry,max_eq_right c1.le,hw]
  have vu : (data s).u s.cut.2 b = u + M := by
    unfold CutData.u; rw [r0,eu]; rfl
  have vw : (data s).w s.cut.2 b = w + M := by
    unfold CutData.w; rw [r1,ew]; rfl
  have hmem : b ∈ (data s).prices s.cut.2 ↔ u + 3/4 ≠ w ∧ w + 3/4 ≠ u := by
    simp only [CutData.prices,mem_ofPred_eq,k0,k1,c0,c1,true_and,vu,vw]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨fun _ => h1 (by linarith),fun _ => h2 (by linarith)⟩
    · rintro ⟨h1,h2⟩
      exact ⟨fun _ => h1 (by linarith),fun _ => h2 (by linarith)⟩
  by_cases huw : u + 3/4 ≠ w ∧ w + 3/4 ≠ u
  · rw [indicator_of_mem (hmem.mpr huw)]
    have ht : (data s).M - (data s).J = tie s := rfl
    have hh (d : Bool) := gain_translate (L := L) hs (ne_bot_of_gt c0) vu vw d
    simp only [CutData.clipped,ht,hh,priced,core,term,← ha,← hj,eu,ew,WithBot.unbotD_coe,
      c0,c1,true_and,ite_true]
    rw [ite_eq_left huw,ite_eq_left huw]
  · rw [indicator_of_notMem (mt hmem.mp huw)]
    simp only [priced,core,term,← ha,← hj,eu,ew,WithBot.unbotD_coe,c0,c1,huw,
      true_and,ite_false,add_zero,ite_self]

end TetrominoDeposition.Sh.Upright.Windows
