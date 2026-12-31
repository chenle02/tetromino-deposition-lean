/- Le Chen. X1b. List maxima are evaluations of the same anchor field. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.PartsTarget
public import TetrominoDeposition.Sh.VacancyLaws.Full

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory ProbabilityTheory Exchange
open scoped ENNReal NNReal
namespace Prices
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {n : Counts}

def eval (T : Time) (A : Sources) (Z : AnchorField) :=
  ⨆ i : Fin A.size, A.offer i + (Z (A.site i) ⟨(0,T),bot_le⟩).2 .output 0

lemma eval_meas (T : Time) (A : Sources) : Measurable (eval T A) := by
  unfold eval
  exact Measurable.iSup fun i => measurable_const.add (by fun_prop)

lemma realize (hn : good n) (T : Time) (i : ℤ) :
    ∃ p, path n (pre T) (post 0) p ∧ p.start = i ∧ pay p = Bound.flat n T i := by
  obtain ⟨v,hv,h⟩ := cont_max hn (span_pre (show (0:Time) ≤ T from bot_le)) i
  obtain ⟨p,hp,he,rfl⟩ := h.1
  rw [continuation_eq hn (show (0:Time) ≤ T from bot_le),WithBot.coe_eq_coe] at hv
  obtain ⟨q,hq,hf⟩ := path_exists hn (span_instant 0) p.finish
  have hz := instant_only hn.1 hq
  simp only [ring,lt_self_iff_false,false_and,ite_false] at hz
  exact ⟨p.join q,(glue hp hq hf.symm).1,he,by rw [pay_join,hz.2,add_zero]; exact hv.symm⟩

lemma evaluate (hn : good n) (T : Time) (A : Sources) :
    maximum n T A = eval T A (anchorField 1 n) := by
  have : Nonempty (Fin A.size) := ⟨⟨0,A.nonempty⟩⟩
  obtain ⟨v,h⟩ := totals_max hn A (full_span T)
  rw [maximum,h.csSup_eq]
  change v = ⨆ i : Fin A.size, A.offer i + Bound.flat n T (A.site i)
  apply le_antisymm
  · obtain ⟨p,hp,i,hs,rfl⟩ := h.1
    apply le_ciSup_of_le (finite_range _).bddAbove i
    exact add_le_add_right (by rw [← hs]; exact Bound.whole hn hp) _
  apply ciSup_le
  intro i
  obtain ⟨p,hp,hs,hv⟩ := realize hn T (A.site i)
  exact h.2 ⟨p,hp,i,hs,by rw [hv]⟩

lemma max_lp (hq : AnchorLayer.{u}) (hN : Clocks P N) (T : Time) (A : Sources) :
    MemLp (fun ω => maximum (N ω) T A) 2 P := by
  obtain ⟨_,_,h⟩ := hq.2.2.2.1.1 2 (T:ℝ)
  have hi := (h 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN ⟨(0,T),bot_le⟩ (by simp [Sh.span])).1
  let F := fun (i : Fin A.size) (ω : Ω) => A.offer i + Bound.flat (N ω) T (A.site i)
  have fm (i) : MemLp (F i) 2 P := by
    have hf : MemLp (fun ω => Bound.flat (N ω) T (A.site i)) 2 P := by
      simpa [Bound.flat] using (hi (A.site i) .output 0).1
    exact (memLp_const _).add hf
  have : Nonempty (Fin A.size) := ⟨⟨0,A.nonempty⟩⟩
  have hfield := (hq.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 0
  apply (memLp_finsetSum Finset.univ (fun i _ => (fm i).norm)).mono'
  · apply AEMeasurable.aestronglyMeasurable
    refine ((eval_meas T A).comp_aemeasurable hfield.aemeasurable_snd).congr ?_
    exact (Cell.search_event hN).mono fun _ h => (evaluate h.1 T A).symm
  filter_upwards [Cell.search_event hN] with ω hn
  rw [evaluate hn.1]
  obtain ⟨i,he⟩ := (range_nonempty (fun i => F i ω)).csSup_mem (finite_range _)
  change ‖sSup (range fun i => F i ω)‖ ≤ ∑ i, ‖F i ω‖
  rw [← he]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (F j ω)) (Finset.mem_univ i)

lemma shift_law (hq : AnchorLayer.{u}) (hN : Clocks P N)
    {f : AnchorField → ℝ} (hf : Measurable f) {x y : Ω → ℝ}
    (hx : ∀ ω, good (N ω) → x ω = f (shift (-1) (anchorField 1 (N ω))))
    (hy : ∀ ω, good (N ω) → y ω = f (anchorField 1 (N ω))) :
    IdentDistrib x y P P := by
  have hd := ((hq.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 (-1)).comp hf
  exact (IdentDistrib.of_ae_eq hd.aemeasurable_fst
    ((Cell.search_event hN).mono fun ω h => (hx ω h.1).symm)).symm.trans
    (hd.trans (IdentDistrib.of_ae_eq hd.aemeasurable_snd
      ((Cell.search_event hN).mono fun ω h => (hy ω h.1).symm)))

lemma max_mean (hq : AnchorLayer.{u}) (hN : Clocks P N) (T : Time) (A : Sources) :
    (∫ ω, maximum (N ω) T (left A) ∂P) = ∫ ω, maximum (N ω) T A ∂P := by
  apply IdentDistrib.integral_eq
  apply shift_law hq hN (eval_meas T A)
  · intro ω h
    rw [evaluate h]
    simp [eval,left,shift,sub_eq_add_neg]
  exact fun _ h => evaluate h T A

end Prices

end TetrominoDeposition.Sh.Vacancy
