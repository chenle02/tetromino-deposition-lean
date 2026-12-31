/-
Le Chen. T:sh-order, II. Tilted optima and planarity via S0. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Words
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

open Shells Shells.CuttingPlanarity
open Anchor

variable {n : Counts} {s t : Time} {x y q : ℤ} {cs : List ℤ}

lemma score_prices (hn : good n) (w : Window) (y : ℤ) (u : ℝ) :
    IsGreatest {r : ℝ | ∃ x q : ℤ, q ∈ prices n M w.val.1 w.val.2 x y ∧
      r = (q:ℝ) + u*((x:ℝ)-y)} (score 1 n Sh.full y w .output u) := by
  have h := run_maximum (s := w.val.1) (t := w.val.2) hn M (fun x => u * x) y
  rw [← (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn Sh.full y w u).1]
  obtain ⟨i,p,hp,he⟩ := h.1
  refine ⟨⟨i,p,hp,by rw [he]; ring⟩,?_⟩
  rintro _ ⟨j,r,hr,rfl⟩
  have h₁ := h.2 ⟨j,r,hr,rfl⟩
  linarith only [h₁]

lemma attain (hn : good n) (w : Window) (y : ℤ) (u : ℝ) :
    ∃ x q : ℤ, q ∈ prices n M w.val.1 w.val.2 x y ∧
      score 1 n Sh.full y w .output u = (q:ℝ) + u * ((x:ℝ) - y) :=
  (score_prices hn w y u).1

lemma word_le (hn : good n) {p : List ℤ × ℤ × ℤ}
    (hp : word n M 0 y (Ioc 0 s) p.1 p.2.1 p.2.2) (u : ℝ) :
    (p.2.2:ℝ) + u * ((p.2.1:ℝ) - y) ≤ score 1 n Sh.full y (initialWindow s) .output u :=
  (score_prices hn (initialWindow s) y u).2 ⟨_,_,⟨_,hp⟩,rfl⟩

lemma exchange (hn : good n) {i j r : ℤ} (hxy : x ≤ y) (hij : j ≤ i)
    (hx : q ∈ prices n M 0 t i x) (hy : r ∈ prices n M 0 t j y) :
    ∃ a b : ℤ, a ∈ prices n M 0 t j x ∧ b ∈ prices n M 0 t i y ∧
      (a:ℝ) + b = q + (r:ℝ) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨e,he⟩ := hy
  have ha := (pathAgreement n hn).2 0 t bot_le
  obtain ⟨p,hp,px,pi,_,pv⟩ := ((ha x i).1 l q).mp hl.move
  obtain ⟨d,hd,dy,dj,_,dv⟩ := ((ha y j).1 e r).mp he.move
  have hg := ((geometry n hn).2 _ _ (span_pre (bot_le : (0:Time) ≤ t))).2 p d hp hd
  obtain ⟨c,hc⟩ := hg.1 (by rwa [px,dy]) (by rwa [dj,pi])
  obtain ⟨hu,hv,hs⟩ := hg.2 c hc
  have eq := (meet_join (cutting _) hp hd hc).2
  have eq' := (meet_join (cutting _) hd hp (meet_symm hc)).2
  obtain ⟨a,ha',ea⟩ := word.of_move (b := M)
    (((ha x j).1 _ _).mpr ⟨_,hu,eq.1.trans px,eq.2.1.trans dj,rfl,rfl⟩)
  obtain ⟨b,hb',eb⟩ := word.of_move (b := M)
    (((ha y i).1 _ _).mpr ⟨_,hv,eq'.1.trans dy,eq'.2.1.trans pi,rfl,rfl⟩)
  exact ⟨a,b,⟨_,ha'⟩,⟨_,hb'⟩,by rw [← ea,← eb,hs,pv,dv]⟩

/-- In the crossing case exchange the tails of the two optimal histories.
The preserved sum is the total number of paid decisions. -/
lemma grid_exchange (hn : good n) (t : Time)
    {h : ℝ} (hh : 0 < h) {i j : ℤ} (hij : i ≤ j) :
    score 1 n Sh.full i (initialWindow t) .output h ≤
      score 1 n Sh.full j (initialWindow t) .output h + h * ((j : ℝ) - i) +
      (score 1 n Sh.full i (initialWindow t) .output 0 -
        score 1 n Sh.full j (initialWindow t) .output 0) := by
  obtain ⟨x,p,hp,ep⟩ := attain hn (initialWindow t) i h
  obtain ⟨y,q,hq,eq⟩ := attain hn (initialWindow t) j 0
  have hl := (score_prices hn (initialWindow t) i 0).2
  have hr := (score_prices hn (initialWindow t) j h).2
  rw [ep,eq]
  rcases le_total x y with hxy|hyx
  · have he := mul_le_mul_of_nonneg_left (show (x:ℝ) ≤ y by exact_mod_cast hxy) hh.le
    linarith only [hl ⟨x,p,hp,rfl⟩,hr ⟨y,q,hq,rfl⟩,he]
  · obtain ⟨a,b,ha,hb,he⟩ := exchange (t := t) hn hij hyx hp hq
    linarith only [hl ⟨y,a,ha,rfl⟩,hr ⟨x,b,hb,rfl⟩,he]

end TetrominoDeposition.Sh.PhysicalScale
