/- Le Chen. X3. Rightmost optimality at a cut and a path through a prescribed arrival. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Cap

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

variable {n : Counts} {T t : Time} {A B : Sources} {c : Layer} {p q : History}

lemma full_span (T : Time) : Span (pre T) (post 0) :=
  ⟨pre_layer _ _,post_layer _ _,(pre_le_post T).trans (post_zero T),le_rfl⟩

lemma full_opt (hn : good n) (A : Sources) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) :
    Opt (arrival n A (pre T) c) (continuation n c (post 0)) (maximum n T A) := by
  obtain ⟨v,hv,h⟩ := (listMaxima n hn A _ _ (full_span T)).2.2
  rw [maximum,hv.csSup_eq]
  exact (h c hc hi).1

def Right (F H : Scores) (x : ℤ) (m : ℝ) : Prop :=
  Opt F H m ∧ F x + H x = ↑m ∧ ∀ y, x < y → F y + H y < ↑m

lemma right_score (hn : good n) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) (hp : extreme n A (pre T) (post 0) true p)
    (he : p.site c = i) :
    Right (arrival n A (pre T) c) (continuation n c (post 0)) i (maximum n T A) := by
  have h := full_opt hn A hc hi
  obtain ⟨v,hv,hm⟩ := hp.1.2
  have hmax : maximum n T A = v := hm.csSup_eq
  refine ⟨h,le_antisymm (h.leAt i) ?_,?_⟩
  · rw [hmax]
    exact (threshold hn A (full_span T) hc hi i v).mpr ⟨_,_,hp.1.1,hv,he,le_rfl⟩
  intro y hy
  rw [hmax]
  by_contra! e
  obtain ⟨q,w,hq,hw,he',hle⟩ := (threshold hn A (full_span T) hc hi y v).mp e
  have eq : v = w := le_antisymm hle (hm.2 ⟨q,hq,hw⟩)
  subst w
  have le : q.site c ≤ p.site c := hp.2 q ⟨hq,_,hw,hm⟩ c (on_path hp.1.1 hc hi)
  exact hy.not_ge (he' ▸ he ▸ le)

lemma through_exists (hn : good n) (A : Sources) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) {x : ℤ} {v h : ℝ}
    (hu : arrival n A (pre T) c x = ↑u)
    (hv : continuation n c (post 0) x = ↑v)
    (hs : maximum n T A - u - v ∈ Icc 0 h) :
    ∃ p, Through n T A c x h p := by
  have ht : ↑(u+v) ≤ arrival n A (pre T) c x + continuation n c (post 0) x := by
    rw [hu,hv,WithBot.coe_add]
  obtain ⟨p,_,hp,⟨k,hk,rfl⟩,hx,le⟩ := (threshold hn A (full_span T) hc hi x _).mp ht
  obtain ⟨pl,pr,he,hst,_⟩ := cut_path hp hc hi
  have hl := arrival_le (arrival_best hn A _ _ x)
    ⟨_,pl,⟨k,hst.trans hk,rfl⟩,he.trans hx⟩
  rw [hu,WithBot.coe_le_coe] at hl
  obtain ⟨v',hv',hm⟩ := cont_max hn (show Span c (post 0) from
    ⟨hc,post_layer _ _,hi.2,le_rfl⟩) x
  have hr := hm.2 ⟨_,pr,hx,rfl⟩
  rw [hv,WithBot.coe_eq_coe] at hv'
  subst v'
  rw [pay_split hp (on_path hp hc hi)] at le
  refine ⟨p,hp,hx,k,hk,?_,?_,?_⟩
  · rw [hu,WithBot.coe_eq_coe]; linarith
  · rw [hv,WithBot.coe_eq_coe]; linarith
  · rw [pay_split hp (on_path hp hc hi)]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

end TetrominoDeposition.Sh.Vacancy.Bounds
