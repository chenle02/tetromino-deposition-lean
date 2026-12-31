/- Le Chen. Attainment and exact threshold sets for repeated offers. -/
module

public import TetrominoDeposition.Sh.Anchor.Finite

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

lemma offered_finite (hn : good n) (A : Sources) (a b : Layer) :
    {p | path n a b p ∧ ∃ v, fromList A p v}.Finite := by
  apply (Set.finite_iUnion (fun i : Fin A.size => paths_finite hn a b (A.site i))).subset
  rintro p ⟨hp,_,i,he,_⟩
  exact mem_iUnion.mpr ⟨i,hp,he⟩

lemma totals_finite (hn : good n) (A : Sources) (a b : Layer) :
    (totals n A a b).Finite := by
  apply (Set.finite_iUnion (fun i : Fin A.size =>
    (paths_finite hn a b (A.site i)).image (fun p => A.offer i + pay p))).subset
  rintro v ⟨p,hp,i,he,rfl⟩
  exact mem_iUnion.mpr ⟨i,p,⟨hp,he⟩,rfl⟩

lemma top_max {S : Set ℝ} {v : ℝ} (h : IsGreatest S v) : top S = ↑v := by
  rw [top,ite_eq_left ⟨v,h.1⟩,h.csSup_eq]

private lemma greatest {S : Set ℝ} (hf : S.Finite) (he : S.Nonempty) :
    ∃ v, IsGreatest S v := by
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image S id hf he
  exact ⟨v,hv,fun _ hw => hmax _ hw⟩

lemma arrival_best (hn : good n) (A : Sources) (a b : Layer) (x : ℤ) :
    Best {v | ∃ p, path n a b p ∧ fromList A p v ∧ p.finish = x} (arrival n A a b x) := by
  let S := {v | ∃ p, path n a b p ∧ fromList A p v ∧ p.finish = x}
  have hf : S.Finite := (totals_finite hn A a b).subset
    (by rintro v ⟨p,hp,hv,_⟩; exact ⟨p,hp,hv⟩)
  rcases S.eq_empty_or_nonempty with he|he
  · exact .inl ⟨he,show top S = ⊥ by simp [he,top]⟩
  obtain ⟨v,hv⟩ := greatest hf he
  exact .inr ⟨v,hv,top_max hv⟩

lemma cont_max (hn : good n) (hab : Span a b) (x : ℤ) :
    ∃ v : ℝ, continuation n a b x = ↑v ∧
      IsGreatest {r | ∃ p, path n a b p ∧ p.start = x ∧ r = pay p} v := by
  let S := {r | ∃ p, path n a b p ∧ p.start = x ∧ r = pay p}
  have hf : S.Finite := ((paths_finite hn a b x).image pay).subset
    (by rintro v ⟨p,hp,he,rfl⟩; exact ⟨p,⟨hp,he⟩,rfl⟩)
  obtain ⟨p,hp,hs⟩ := path_exists hn hab x
  obtain ⟨v,hv⟩ := greatest hf ⟨_,p,hp,hs,rfl⟩
  exact ⟨v,top_max hv,hv⟩

lemma totals_max (hn : good n) (A : Sources) (hab : Span a b) :
    ∃ M, IsGreatest (totals n A a b) M := by
  let i : Fin A.size := ⟨0,A.nonempty⟩
  obtain ⟨p,hp,hs⟩ := path_exists hn hab (A.site i)
  exact greatest (totals_finite hn A a b) ⟨_,p,hp,i,hs,rfl⟩

lemma arrival_le {S : Set ℝ} {v : WithBot ℝ} {w : ℝ} (h : Best S v) (hw : w ∈ S) :
    ↑w ≤ v := by
  rcases h with ⟨rfl,_⟩|⟨_,hm,rfl⟩
  · cases hw
  exact WithBot.coe_le_coe.mpr (hm.2 hw)

lemma threshold (hn : good n) (A : Sources) (hab : Span a b)
    (hc : IsLayer none c) (hi : c ∈ Icc a b) (x : ℤ) (h : ℝ) :
    ↑h ≤ arrival n A a c x + continuation n c b x ↔
      ∃ p v, path n a b p ∧ fromList A p v ∧ p.site c = x ∧ h ≤ v := by
  obtain ⟨d,hd,hdm⟩ := cont_max hn (show Span c b from ⟨hc,hab.2.1,hi.2,hab.2.2.2⟩) x
  rw [hd]
  constructor
  · intro ht
    rcases arrival_best hn A a c x with ⟨_,he⟩|⟨r,hr,he⟩
    · simp [he] at ht
    rw [he,← WithBot.coe_add,WithBot.coe_le_coe] at ht
    obtain ⟨p,hp,⟨i,hs,hr'⟩,hx⟩ := hr.1
    obtain ⟨q,hq,hx',hd'⟩ := hdm.1
    obtain ⟨hu,_,hl,_⟩ := glue hp hq (hx.trans hx'.symm)
    refine ⟨_,_,hu,⟨i,hs,?_⟩,?_,ht⟩
    · rw [hr',hd',pay_join,add_assoc]
    · rw [hl c le_rfl,← hp.2.2]
      exact hx
  · rintro ⟨p,v,hp,⟨i,hs,rfl⟩,hx,hle⟩
    obtain ⟨hl,hr,he,hs',_⟩ := cut_path hp hc hi
    have hu := arrival_le (arrival_best hn A a c x)
      ⟨_,hl,⟨i,hs'.trans hs,rfl⟩,he.trans hx⟩
    have hv := hdm.2 ⟨_,hr,hx,rfl⟩
    rw [pay_split hp (on_path hp hc hi),← add_assoc] at hle
    exact (WithBot.coe_le_coe.mpr hle).trans (by
      rw [WithBot.coe_add]; exact add_le_add hu (WithBot.coe_le_coe.mpr hv))

theorem listMaxima : ListMaxima := by
  intro n hn A a b hab
  obtain ⟨M,hM⟩ := totals_max hn A hab
  refine ⟨arrival_best hn A a b,cont_max hn hab,M,hM,?_⟩
  intro c hc hi f
  have ht := threshold hn A hab hc hi
  have hu (x : ℤ) : f x ≤ ↑M := by
    generalize he : f x = z
    cases z with
    | bot => exact bot_le
    | coe y =>
      obtain ⟨p,v,hp,hv,_,hle⟩ := (ht x y).mp he.symm.le
      exact WithBot.coe_le_coe.mpr (hle.trans (hM.2 ⟨p,hp,hv⟩))
  obtain ⟨p,hp,hv⟩ := hM.1
  refine ⟨⟨⟨p.site c,le_antisymm (hu _) ((ht _ _).mpr ⟨p,M,hp,hv,rfl,le_rfl⟩)⟩,
    by rintro _ ⟨x,rfl⟩; exact hu x⟩,?_,ht⟩
  intro h
  apply ((offered_finite hn A a b).image (fun q => q.site c)).subset
  intro x hx
  obtain ⟨q,v,hq,hv',he,_⟩ := (ht x h).mp hx
  exact ⟨q,⟨hq,v,hv'⟩,he⟩

end TetrominoDeposition.Sh.Anchor
