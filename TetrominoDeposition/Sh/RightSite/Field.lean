/-
Le Chen. P:sh-cuts, Chapter 20. Read the ordinary maximum and translate both classes in law.
-/
module

public import TetrominoDeposition.Sh.RightSiteTarget
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Stop
public import TetrominoDeposition.Cell.Sites

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Sh.Cuts
open Graphical Anchor Vacancy

variable {n : Counts} {T : Time} {A : Sources} {j : ℤ} {r : ℝ}

/-- A measurable version of the flat anchor field, including exceptional inputs. -/
def field (T : Time) (n : Counts) : Profile ℝ :=
  run 1 n full 0 (fun _ => 0) T

lemma field_score (hn : good n) (T : Time) (i : ℤ) :
    field T n i = score 1 n full i (Cell.initialWindow T) .output 0 := by
  have h := (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full i (Cell.initialWindow T) 0).1
  simp only [zero_mul,sub_zero] at h
  exact h

lemma field_meas (T : Time) (i : ℤ) : Measurable fun n => field T n i := by
  obtain ⟨f,hf,h⟩ := causal 1 0 T i
  change Measurable fun n => flow (step 1) n (Cell.marks full) 0 (fun _ => 0) T i
  simp_rw [h]
  exact hf.comp (((measurable_stopped T).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const)

lemma field_shift (hn : good n) (T : Time) (d i : ℤ) :
    field T (shift d n) i = field T n (i+d) :=
  congrFun (translate_flow (reads_step 1) hn (Cell.marks full) d 0 (fun _ => 0) T) i

/-- The extra face at physical zero costs no reward. -/
lemma field_greatest (hn : good n) (T : Time) (i : ℤ) :
    IsGreatest {v | ∃ p, path n (pre T) (post 0) p ∧ p.start = i ∧ v = pay p}
      (field T n i) := by
  have hs := span_pre (show 0 ≤ T from zero_le)
  obtain ⟨v,hv,hm⟩ := cont_max hn hs i
  rw [continuation_eq hn (show 0 ≤ T from zero_le),WithBot.coe_eq_coe] at hv
  rw [(field_score hn T i).trans hv]
  have hz {p : Shells.History} (hp : path n (pre 0) (post 0) p) : pay p = 0 := by
    have h := instant_only hn.1 hp
    rw [ite_eq_right (show ¬ring n p.start 0 from fun hr => lt_irrefl _ hr.1)] at h
    exact h.2
  constructor
  · obtain ⟨p,hp,hi,he⟩ := hm.1
    obtain ⟨q,hq,hf⟩ := path_exists hn (span_instant 0) p.finish
    refine ⟨_,(glue hp hq hf.symm).1,hi,?_⟩
    rw [pay_join,hz hq,add_zero,he]
  · rintro _ ⟨p,hp,hi,rfl⟩
    have hc : pre 0 ∈ Icc (pre T) (post 0) := ⟨hs.2.2.1,pre_le_post 0⟩
    obtain ⟨hl,hr,_,he,_⟩ := cut_path hp hs.2.1 hc
    rw [pay_split hp (on_path hp hs.2.1 hc),hz hr,add_zero]
    exact hm.2 ⟨_,hl,he.trans hi,rfl⟩

lemma indices (A : Sources) : (Finset.univ : Finset (Fin A.size)).Nonempty :=
  ⟨⟨0,A.nonempty⟩,Finset.mem_univ _⟩

def offered (T : Time) (A : Sources) (n : Counts) : ℝ :=
  Finset.univ.sup' (indices A) fun i => A.offer i + field T n (A.site i)

lemma offered_meas (T : Time) (A : Sources) : Measurable (offered T A) := by
  have h := Finset.measurable_sup' (indices A)
    (f := fun i n => A.offer i + field T n (A.site i))
    (fun i _ => measurable_const.add (field_meas T _))
  convert h using 1
  funext n
  exact (Finset.sup'_apply (indices A) (fun i n => A.offer i + field T n (A.site i)) n).symm

lemma offered_le (i : Fin A.size) :
    A.offer i + field T n (A.site i) ≤ offered T A n :=
  Finset.le_sup' (f := fun k => A.offer k + field T n (A.site k)) (Finset.mem_univ i)

lemma offered_at (T : Time) (A : Sources) (n : Counts) :
    ∃ i, offered T A n = A.offer i + field T n (A.site i) := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' (indices A)
    (fun k => A.offer k + field T n (A.site k))
  exact ⟨i,he⟩

lemma maximum_eq (hn : good n) (T : Time) (A : Sources) :
    maximum n T A = offered T A n := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i,hi⟩ := offered_at T A n
    obtain ⟨p,hp,hs,hv⟩ := (field_greatest hn T (A.site i)).1
    exact ⟨p,hp,i,hs,hi.trans (congrArg (A.offer i + ·) hv)⟩
  · rintro _ ⟨p,hp,i,hs,rfl⟩
    exact (add_le_add_right ((field_greatest hn T (A.site i)).2 ⟨p,hp,hs,rfl⟩) _).trans
      (offered_le i)

lemma gap_eq (hn : good n) (T : Time) (A : Sources) (j : ℤ) (r : ℝ) :
    delta n T A (single j r) = offered T A n - (r + field T n j) := by
  obtain ⟨i,hi⟩ := offered_at T (single j r) n
  rw [Vacancy.delta,maximum_eq hn,maximum_eq hn,hi]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

omit [IsProbabilityMeasure P] in
lemma shifted_clocks (hc : Clocks P N) (d : ℤ) :
    Clocks P (fun ω => shift d (N ω)) := by
  obtain ⟨hm,hr,hi,hj,hl⟩ := hc
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  exact ⟨hf.comp hm,hr.mono fun ω hw i => hw (i+d),
    hi.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel),fun i => hj (i+d),
    fun i => hl (i+d)⟩

lemma next_law (hc : Clocks P N) (T : Time) (A : Sources) (j : ℤ) (r : ℝ) :
    IdentDistrib (fun ω => delta (N ω) T (left A) (single j r))
      (fun ω => delta (N ω) T A (single (j+1) r)) P P := by
  have hc' := shifted_clocks hc 1
  have hd : IdentDistrib N (fun ω => shift 1 (N ω)) P P :=
    Cell.independent_family hc.2.2.1 hc'.2.2.1 (fun _ => hc.1.eval)
      (fun _ => hc'.1.eval) fun i => Cell.site_law hc hc' i i
  let f := fun n => offered T (left A) n - (r + field T n j)
  have hf : Measurable f := (offered_meas T _).sub (measurable_const.add (field_meas T j))
  have h := hd.comp hf
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [(depth_and_good hc).2] with ω hn
    exact (gap_eq hn T (left A) j r).symm
  · filter_upwards [(depth_and_good hc).2] with ω hn
    change offered T (left A) (shift 1 (N ω)) - (r + field T (shift 1 (N ω)) j) = _
    rw [gap_eq hn,field_shift hn]
    simp only [offered,left,field_shift hn,sub_add_cancel]
    rfl

end TetrominoDeposition.Sh.Cuts
