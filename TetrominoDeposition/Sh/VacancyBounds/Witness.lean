/- Le Chen. X3. Exchange at a meeting contradicts the two strict labels. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Winners

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

variable {n : Counts} {T t : Time} {A B : Sources} {c : Layer} {p q : History}

lemma apart_prefixes (hn : good n) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0))
    (hb : boundary (rows n T A B c) b z) {s : ℝ}
    (hp : Through n T A c z s p) (hq : Through n T B c (z+1) s q) :
    (p.restrict (pre T) c).Apart (q.restrict (pre T) c) none := by
  obtain ⟨hp,hx,i,hi',hu,_⟩ := hp
  obtain ⟨hq,hy,j,hj,hw,_⟩ := hq
  obtain ⟨pl,_,pe,ps,_⟩ := cut_path hp hc hi
  obtain ⟨ql,_,qe,qs,_⟩ := cut_path hq hc hi
  intro r hr
  have hs : Span (pre T) c := ⟨pre_layer _ _,hc,hi.1,hi.2⟩
  obtain ⟨h1,h2,he⟩ := (((geometry n hn).2 _ _ hs).2 _ _ pl ql).2 r hr
  obtain ⟨_,h₁,h₁',_⟩ := meet_join (cutting _) pl ql hr
  obtain ⟨_,h₂,h₂',_⟩ := meet_join (cutting _) ql pl (meet_symm hr)
  have ha := arrival_le (arrival_best hn A _ _ (z+1))
    ⟨_,h1,⟨i,h₁.trans (ps.trans hi'),rfl⟩,h₁'.trans (qe.trans hy)⟩
  have hd := arrival_le (arrival_best hn B _ _ z)
    ⟨_,h2,⟨j,h₂.trans (qs.trans hj),rfl⟩,h₂'.trans (pe.trans hx)⟩
  obtain ⟨hL,hR⟩ := hb
  simp only [rows,hu,hw] at hL hR
  have ha' := ha.trans_lt hR
  have hd' := (add_le_add_left hd (↑b : WithBot ℝ)).trans_lt hL
  rw [← WithBot.coe_add,WithBot.coe_lt_coe] at ha' hd'
  linarith only [ha',hd',he]

lemma witnesses (hn : good n) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) {o : Exchange.Cut} (he : face T o.1.toNNReal = c)
    (hv : Ranges (rows n T A B c) o.2) {s : ℝ}
    (hI : Interval (rows n T A B c) o.2)
    (hD : Deficits (rows n T A B c) o.2 (maximum n T A) (maximum n T B) s) :
    Witnesses n T A B o s := by
  obtain ⟨u,w,hu,hw,h₁,h₂⟩ := hD
  obtain ⟨p,hp⟩ := through_exists hn A hc hi hu (hv.2.1 _) h₁
  obtain ⟨q,hq⟩ := through_exists hn B hc hi hw (hv.2.1 _) h₂
  unfold Witnesses atAge
  rw [he]
  refine ⟨hI,p,q,hp,hq,?_⟩
  obtain ⟨l,r,lt,h⟩ := hI
  obtain ⟨b,hb⟩ := exists_between lt
  exact apart_prefixes hn hc hi (h b hb) hp hq

end TetrominoDeposition.Sh.Vacancy.Bounds
