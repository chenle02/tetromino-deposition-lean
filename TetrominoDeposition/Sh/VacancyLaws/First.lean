/- Le Chen. X1b. Locating the earliest common layer, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLawsTarget
public import TetrominoDeposition.Sh.Anchor.Extremes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n : Counts} {A B : Sources} {T t u : Time} {p q : History} {c : Layer}

lemma whole (T : Time) : Span (pre T) (post 0) :=
  ⟨pre_layer _ _,post_layer _ _,(pre_le_post T).trans (post_zero _),le_rfl⟩

lemma right_site {p' : History} (hp : extreme n A (pre T) (post 0) true p)
    (hp' : extreme n A (pre T) (post 0) true p')
    (hc : IsLayer none c) (hi : c ∈ Icc (pre T) (post 0)) :
    p.site c = p'.site c :=
  le_antisymm (hp'.2 _ hp.1 c (on_path hp'.1.1 hc hi))
    (hp.2 _ hp'.1 c (on_path hp.1.1 hc hi))

lemma meet_given (h : rightPair n T A B p q) :
    meets n T A B ↔ ∃ c, p.MeetsAt q none c := by
  constructor
  · rintro ⟨p',q',h',c,hc⟩
    have hi := hc.1.2
    rw [h'.1.1.1.2.1,h'.1.1.1.2.2] at hi
    refine ⟨c,CuttingPlanarity.meets h.1.1.1 h.2.1.1 hc.1.1 hi ?_⟩
    rw [right_site h.1 h'.1 hc.1.1 hi,right_site h.2 h'.2 hc.1.1 hi]
    exact hc.2.2
  exact fun he => ⟨p,q,h,he⟩

-- Adapt Shells/CuttingPlanarity/Witness.reversal_post to equality.
private lemma common_post (hp : path n (pre T) (post 0) p) (hq : path n (pre T) (post 0) q)
    (hs : p.start < q.start) (hc : pre T ≤ c) (h : p.site c = q.site c) :
    ∃ d ∈ unionSteps p q, d.post ≤ c ∧ p.site d.post = q.site d.post := by
  let S := {d ∈ unionSteps p q | d.post ≤ c}
  have he : S.Nonempty := by
    by_contra hn
    have hlt : ∀ d ∈ unionSteps p q, c < d.post :=
      fun d hd => lt_of_not_ge fun le => hn ⟨d,hd,le⟩
    have ep := site_quiet hp.1.2.2.2.1 (hp.2.1.trans_le hc)
      (fun d hd _ => hlt d (List.mem_append.mpr (.inl hd)))
    have eq := site_quiet hq.1.2.2.2.1 (hq.2.1.trans_le hc)
      (fun d hd _ => hlt d (List.mem_append.mpr (.inr hd)))
    rw [← ep,← eq,site_initial hp.1,site_initial hq.1] at h
    exact hs.ne h
  have hf : S.Finite := (unionSteps p q).finite_toSet.subset fun _ hd => hd.1
  obtain ⟨d,⟨hd,hle⟩,hm⟩ := Set.exists_max_image S Decision.post hf he
  have hlt : ∀ e ∈ unionSteps p q, d.post < e.post → c < e.post :=
    fun e hmem lt => lt_of_not_ge fun le => lt.not_ge (hm e ⟨hmem,le⟩)
  refine ⟨d,hd,hle,?_⟩
  rw [site_quiet hp.1.2.2.2.1 hle (fun e he => hlt e (List.mem_append.mpr (.inl he))),
      site_quiet hq.1.2.2.2.1 hle (fun e he => hlt e (List.mem_append.mpr (.inr he)))]
  exact h

lemma initial_order (hs : Separated A B) (h : rightPair n T A B p q) : p.start < q.start := by
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := h.1.1.2
  obtain ⟨_,⟨j,hj,_⟩,_⟩ := h.2.1.2
  rw [hi,hj]
  exact hs _ _

lemma first_step (hn : good n) (hs : Separated A B) (h : rightPair n T A B p q)
    (he : meets n T A B) :
    ∃ t ∈ Ioc 0 T, p.site (pre t) < q.site (pre t) ∧ p.site (post t) = q.site (post t) := by
  have hp := h.1.1.1
  have hq := h.2.1.1
  have hl := initial_order hs h
  obtain ⟨c,hc⟩ := (meet_given h).mp he
  have ha := hp.2.1.symm.trans_le hc.1.2.1
  obtain ⟨e,he',_,heq⟩ := common_post hp hq hl ha hc.2.2
  let S := {d ∈ unionSteps p q | p.site d.post = q.site d.post}
  have hf : S.Finite := (unionSteps p q).finite_toSet.subset fun _ hd => hd.1
  obtain ⟨d,⟨hd,eq⟩,hm⟩ := Set.exists_min_image S Decision.post hf ⟨e,he',heq⟩
  have hex : ∃ t : Time, 0 < t ∧ pre T ≤ pre t ∧ d.post = post t := by
    rcases List.mem_append.mp hd with hx|hx
    · obtain ⟨t,ha,_,hr,ed,_⟩ := step_info hn.1 (whole T) hp hx
      exact ⟨t,hr.1,ha,ed⟩
    obtain ⟨t,ha,_,hr,ed,_⟩ := step_info hn.1 (whole T) hq hx
    exact ⟨t,hr.1,ha,ed⟩
  obtain ⟨t,ht,hT,ed⟩ := hex
  have htT : t ≤ T := by
    have hh : -(T:ℝ) ≤ -(t:ℝ) := Prod.Lex.monotone_fst _ _ hT
    exact_mod_cast neg_le_neg_iff.mp hh
  refine ⟨t,⟨ht,htT⟩,?_,ed ▸ eq⟩
  have ho := ((extremes n hn _ _ (whole T) true A).2 B p q h.1 h.2).1 hs (pre t)
    (on_path hp (pre_layer _ _) ⟨hT,(pre_le_post t).trans (post_zero t)⟩)
  apply lt_of_le_of_ne ho
  intro hne
  obtain ⟨f,hf',hle,ef⟩ := common_post hp hq hl hT hne
  exact (pre_lt_post _).not_ge (ed.symm.trans_le ((hm f ⟨hf',ef⟩).trans hle))

end TetrominoDeposition.Sh.Vacancy
