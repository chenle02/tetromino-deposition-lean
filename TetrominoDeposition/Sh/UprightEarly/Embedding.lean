/- Le Chen. I12b. The bar port embeds without changing the time bin or the spatial tolerance. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Reader
public import TetrominoDeposition.Sh.UprightEarly.Sizes
public import TetrominoDeposition.Bar.BaseProofEnds
public import TetrominoDeposition.Bar.RouteProof
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

lemma axis_edge (n : Counts) : axis n = Bar.edgeAxis n := by
  have h : Cell.storeField (Cell.fieldOf 0 full) = 0 := by
    funext i t
    simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits]
  rw [axis,h]
  rfl

lemma route_bar {n : Counts} {s : Time} {w : Set Time} {cs : List ℤ} {x y q : ℤ}
    (h : Route n (Cell.marks full) s y w cs x q) :
    ∃ z, Route n Bar.edgeMarks s y w cs x z := by
  have hc (a t) (hc : cover n Bar.edgeMarks a t) : cover n (Cell.marks full) a t :=
    Cell.cover_iff.mpr ((Bar.barCover n full a t).mp hc)
  induction h with
  | stop h => exact ⟨0,.stop fun t ht hv => h t ht (hc _ _ hv)⟩
  | @step x w t a g c l y z ht hf hi hl hr _ ih =>
    obtain ⟨hz,rfl⟩ := hf
    obtain ⟨z',hz'⟩ := ih
    have hp : x-a ∈ footprint ((1,true) : Mark) := by
      rw [(Bar.barData true).1]
      simpa only [Cell.marks,full,(Cell.cell_data true).1] using hi
    have hr' : c ∈ readers ((1,true) : Mark) := by
      rw [(Bar.barData true).2.1]
      simpa only [Cell.marks,full,(Cell.cell_data true).2.1] using hr
    exact ⟨_,.step ht ⟨hz,rfl⟩ hp (fun t ht hv => hl _ ht (hc _ _ hv)) hr' hz'⟩

lemma bar_le (A : UprightPaths.{u}) {n : Counts} (hn : good n) {d : Data} {p : History}
    (hp : path n (pre d.H) (pre 0) p) :
    ((4 * pay p : ℝ) : WithBot ℝ) ≤ Bar.sMax n Bar.edgeMarks d.H p.start := by
  obtain ⟨⟨q,hq⟩,he⟩ :=
    ((A.agreement _ hn).2 0 d.H zero_le p.start).1 p.finish p.word (pay p) |>.mpr
      ⟨p,hp,rfl,rfl,rfl,rfl⟩
  obtain ⟨z,hz⟩ := route_bar hq
  have hv := (Bar.barValue n full _ _ _ _ _ _ hz).2
  have hval : 4 * pay p = (z:ℝ) := by
    rw [he,hv,reward]
    push_cast
    ring
  have hw : z ∈ Cell.weightsAt n Bar.edgeMarks 0 d.H p.finish p.start := ⟨_,hz⟩
  obtain ⟨r,hr,_⟩ := Cell.optimal_weight hn zero_le
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (Cell.best_weight hn zero_le hw))
  have hle := ((Cell.passage_coe hn zero_le).mp hr).2 hw
  refine le_trans (b := Bar.pval n Bar.edgeMarks 0 d.H p.finish p.start) ?_ ((Bar.sMax_greatest hn _).2 ⟨p.finish,rfl⟩)
  rw [hval,Bar.pval,hr]
  exact WithBot.coe_le_coe.mpr (Int.cast_le.mpr hle)

lemma unbot_le {z : WithBot ℝ} {r : ℝ} (h : ↑r ≤ z) : r ≤ WithBot.unbotD 0 z := by
  obtain ⟨_,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot h)
  exact WithBot.coe_le_coe.mp h

lemma portPair (A : UprightPaths.{u}) (d : Data) (D : ℝ) (_ : 1 ≤ D)
    (m : Counts) (hm : good m) (i x : ℤ)
    (hc : Bar.countedAt m d.H d.H (uprightOffers d.list) D i x) :
    (i,x) ∈ d.pairs (d.slack D) m := by
  obtain ⟨t,hl,hu,ht,hT,k,p,q,y,hp,hq,hk,hj,hx,hy,hxy,hd,h₁,h₂⟩ := hc
  have hh : Bar.edgeAxis m = axis m := (axis_edge _).symm
  have h0 : Shells.before 0 = pre 0 := by simp [pre]
  rw [hh,h0] at hp hq
  have hp' : path m (pre d.H) (pre 0) p := hp
  have hq' : path m (pre d.H) (pre 0) q := hq
  have hleft : scored (d.offers true) p (d.list.offer k + pay p) :=
    free_scored.mpr ⟨k,hk,rfl⟩
  have hright : scored (d.offers false) q (0 + pay q) :=
    free_scored.mpr ⟨0,hj.symm,rfl⟩
  obtain ⟨M,hM⟩ := attained A hm (d := d) (b := true) ⟨p,hp',hleft⟩
  obtain ⟨J,hJ⟩ := attained A hm (d := d) (b := false) ⟨q,hq',hright⟩
  have hA : 4*M ≤ Bar.mAVal m Bar.edgeMarks d.H (uprightOffers d.list) := by
    obtain ⟨w,hw,hs⟩ := hM.1
    obtain ⟨j,he,he'⟩ := score_iff.mp hs
    change d.list.site j = w.start at he
    change M = d.list.offer j + pay w at he'
    apply unbot_le
    rw [he',mul_add,WithBot.coe_add]
    have hb := bar_le A hm (d := d) hw
    rw [← he] at hb
    exact le_trans (add_le_add le_rfl hb)
      (Finset.le_sup (f := fun j => ((4*d.list.offer j : ℝ) : WithBot ℝ) +
        Bar.sMax m Bar.edgeMarks d.H (d.list.site j)) (Finset.mem_univ j))
  have hB : 4*J ≤ Bar.mJVal m Bar.edgeMarks d.H (uprightOffers d.list) := by
    obtain ⟨w,hw,hs⟩ := hJ.1
    obtain ⟨j,he,he'⟩ := score_iff.mp hs
    change d.list.j = w.start at he
    change J = 0 + pay w at he'
    have hb := bar_le A hm (d := d) hw
    rw [← he] at hb
    rw [he',zero_add]
    exact unbot_le hb
  change Bar.mAVal _ _ _ _ - (4*d.list.offer k + (Bar.historyReward p:ℝ)) ≤ d.slack D at h₁
  change Bar.mJVal _ _ _ _ - (Bar.historyReward q:ℝ) ≤ d.slack D at h₂
  have hn : 0 ≤ d.slack D := Real.rpow_nonneg (Real.log_nonneg (by linarith [d.H.2])) _
  refine ⟨t,⟨hl,hu⟩,⟨ht,hT⟩,false,p,q,⟨hp',_,M,hleft,hM,?_⟩,
    ⟨hq',_,J,hright,hJ,?_⟩,?_⟩
  · unfold pay; linarith
  · unfold pay; linarith
  · have he : layer (d.H - (t:ℝ).toNNReal,false) = Shells.before (-((d.H:ℝ)-t)) := by
      change Shells.before (-((d.H - (t:ℝ).toNNReal : Time):ℝ)) = _
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hT.le),Real.coe_toNNReal _ ht.le]
    dsimp only
    rw [he]
    refine ⟨hx,?_,hd⟩
    rw [hy,abs_sub_comm]
    exact hxy

end TetrominoDeposition.Sh.Upright.Cuts
