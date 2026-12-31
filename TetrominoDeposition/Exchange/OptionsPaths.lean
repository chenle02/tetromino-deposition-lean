/-
Le Chen. The two witnesses at a cut exist as soon as some price gives the strict labels
and the best values through z and z+1 are close to the maxima. All conditions are on values,
so they are measurable in the cut and the clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsReach

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {hor r : Time} {i x y : ℤ} {p q : History}
  {l : Ordered.Offers} {X : Cell.AxisZ} {a c m : Layer} {s : ℝ}

lemma real_of_le {u : WithBot ℝ} {v : ℝ} (h : (v:WithBot ℝ) ≤ u) : ∃ w : ℝ, (w:WithBot ℝ) = u :=
  WithBot.ne_bot_iff_exists.mp fun e => by
    rw [e] at h
    exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot

/-- A join with both parts recovered. -/
lemma join_parts (hp : Endpoints X none a m i y p) (hq : Endpoints X none m c y x q) :
    (p.join q).restrict a m = p ∧ (p.join q).restrict m c = q := by
  obtain ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩ := hp
  obtain ⟨⟨hq,hf,rfl⟩,hs,rfl⟩ := hq
  obtain ⟨-,-,hC⟩ := CuttingPlanarity.cutting X
  obtain ⟨-,-,h1,h2⟩ := hC p q none hp hq hf.symm hs.symm
  rw [hf] at h2
  exact ⟨h1,h2⟩

/-- A best free continuation. -/
lemma exit_attained (hn : good n) (b : Cell.Bits) (r : Time) (i : ℤ) :
    ∃ p x, Endpoints (pastAxis n b) none (before (-(r:ℝ))) (before (-((0:Time):ℝ))) i x p ∧
      hMax n b r i = ((p.reward:ℝ):WithBot ℝ) := by
  obtain ⟨u,h1,h2⟩ := continues hn b (bot_le : (0:Time) ≤ r) i
  have h3 := (reward_le_pval hn (bot_le : (0:Time) ≤ r) ⟨h1,h2,rfl⟩).trans (pval_le_sMax hn _ _)
  obtain ⟨x,hx⟩ := sMax_attained (b := b) (hor := r) hn i
  rw [hx] at h3
  have h4 : pval n b 0 r x i ≠ ⊥ := fun h => by
    rw [h] at h3
    exact absurd (le_bot_iff.mp h3) WithBot.coe_ne_bot
  obtain ⟨p,h5,h6⟩ := pval_attained (s := 0) hn bot_le h4
  exact ⟨p,x,h5,hx.trans h6⟩

/-- A best arrival from the list. -/
lemma dA_attained (hn : good n) (h : r ≤ hor) (hb : dA n b r hor l y ≠ ⊥) :
    ∃ k p, Endpoints (pastAxis n b) none (before (-(hor:ℝ))) (before (-(r:ℝ))) (l.site k) y p ∧
      dA n b r hor l y = ((l.offer k + p.reward:ℝ):WithBot ℝ) := by
  have : Nonempty (Fin l.size) := ⟨⟨0,l.nonempty⟩⟩
  obtain ⟨k,-,hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : Fin l.size => ((l.offer k:ℝ):WithBot ℝ) + pval n b r hor y (l.site k))
  change dA n b r hor l y = _ at hk
  have h1 : pval n b r hor y (l.site k) ≠ ⊥ := fun e => hb (by rw [hk,e,WithBot.add_bot])
  obtain ⟨p,h2,h3⟩ := pval_attained hn h h1
  exact ⟨k,p,h2,by rw [hk,h3]; rfl⟩

/-- Best arrivals with strict opposite labels at two sites never meet. -/
lemma strict_apart (hn : good n) (h : r ≤ hor) {k : Fin l.size} {bp : ℝ}
    (hp : Endpoints (pastAxis n b) none (before (-(hor:ℝ))) (before (-(r:ℝ))) (l.site k) x p)
    (hq : Endpoints (pastAxis n b) none (before (-(hor:ℝ))) (before (-(r:ℝ))) l.j y q)
    (h1 : dA n b r hor l x = ((l.offer k + p.reward:ℝ):WithBot ℝ))
    (h2 : dJ n b r hor l y = ((q.reward:ℝ):WithBot ℝ))
    (h3 : dJ n b r hor l x + (bp:WithBot ℝ) < dA n b r hor l x)
    (h4 : dA n b r hor l y < dJ n b r hor l y + (bp:WithBot ℝ))
    (hc : IsLayer none c) (hpc : c ∈ Icc p.first p.last) : p.site c ≠ q.site c := by
  intro e
  rw [hp.1.2.1,hp.1.2.2] at hpc
  obtain ⟨p1,p2,r1⟩ := split_at hp.1 hc hpc.1 hpc.2
  obtain ⟨q1,q2,r2⟩ := split_at hq.1 hc hpc.1 hpc.2
  rw [e] at p1 p2
  rw [hp.2.1,hp.2.2] at *
  rw [hq.2.1,hq.2.2] at *
  obtain ⟨u1,u2,-⟩ := join_at p1 q2
  obtain ⟨v1,v2,-⟩ := join_at q1 p2
  have w1 := (le_dA hn h u1).trans_lt h4
  have w2 := (add_le_add_left (reward_le_pval hn h v1) (bp:WithBot ℝ)).trans_lt h3
  rw [h2] at w1
  rw [h1] at w2
  have w1' : l.offer k + ((p.restrict (before (-(hor:ℝ))) c).join
      (q.restrict c (before (-(r:ℝ))))).reward < (q.reward:ℝ) + bp := by exact_mod_cast w1
  have w2' : (((q.restrict (before (-(hor:ℝ))) c).join
      (p.restrict c (before (-(r:ℝ))))).reward:ℝ) + bp < l.offer k + p.reward := by
    exact_mod_cast w2
  rw [u2,r2] at w1'
  rw [v2,r1] at w2'
  push_cast at w1' w2'
  linarith

/-- `PathsAt` from values. -/
theorem paths_of_values (hn : good n) {N : ℝ} {o : Cut} (h0 : 0 ≤ N - o.1) (h1 : 0 ≤ o.1)
    (hP : (priceSet n b (N-o.1).toNNReal N.toNNReal l o).Nonempty)
    (hA : mABot n b N.toNNReal l ≤ dA n b (N-o.1).toNNReal N.toNNReal l o.2 +
      hMax n b (N-o.1).toNNReal o.2 + (s:WithBot ℝ))
    (hJ : mJBot n b N.toNNReal l ≤ dJ n b (N-o.1).toNNReal N.toNNReal l (o.2+1) +
      hMax n b (N-o.1).toNNReal (o.2+1) + (s:WithBot ℝ)) :
    PathsAt n b N l o s := by
  have hN : (N.toNNReal:ℝ) = N := Real.coe_toNNReal _ (by linarith)
  have hR : ((N-o.1).toNNReal:ℝ) = N-o.1 := Real.coe_toNNReal _ h0
  have hle : (N-o.1).toNNReal ≤ N.toNNReal := Real.toNNReal_le_toNNReal (by linarith)
  obtain ⟨bp,s1,s2,-⟩ := id hP
  obtain ⟨k,p1,p2,p3⟩ := dA_attained hn hle (ne_bot_of_gt s1)
  have hj : dJ n b (N-o.1).toNNReal N.toNNReal l (o.2+1) ≠ ⊥ := fun e => by
    rw [e,WithBot.bot_add] at s2
    exact absurd s2 not_lt_bot
  obtain ⟨q1,q2,q3⟩ := pval_attained hn hle hj
  obtain ⟨p4,x4,p5,p6⟩ := exit_attained hn b (N-o.1).toNNReal o.2
  obtain ⟨q4,y4,q5,q6⟩ := exit_attained hn b (N-o.1).toNNReal (o.2+1)
  obtain ⟨p7,p8,p9⟩ := join_at p2 p5
  obtain ⟨q7,q8,q9⟩ := join_at q2 q5
  obtain ⟨p10,p11⟩ := join_parts p2 p5
  obtain ⟨q10,q11⟩ := join_parts q2 q5
  have hz : (-((0:Time):ℝ)) = 0 := by simp
  have wp : Whole n b N.toNNReal (p1.join p4) := whole_iff.mpr p7.1
  have wq : Whole n b N.toNNReal (q1.join q4) := whole_iff.mpr q7.1
  have hap : p1.Apart q1 none := by
    intro c hc
    exact strict_apart hn hle p2 q2 p3 q3 s1 s2 hc.1.1 hc.1.2 hc.2.2
  have tA : mAVal n b N.toNNReal l - (l.offer k + ((p1.join p4).reward:ℝ)) ≤ s := by
    obtain ⟨v,hv⟩ := real_of_le (le_mABot (l := l) hn wp p7.2.1.symm)
    rw [p3,p6,← hv] at hA
    have : v ≤ l.offer k + p1.reward + p4.reward + s := by exact_mod_cast hA
    rw [mAVal,← hv,p8]
    push_cast
    change v - _ ≤ s
    linarith
  have tJ : mJVal n b N.toNNReal l - ((q1.join q4).reward:ℝ) ≤ s := by
    obtain ⟨v,hv⟩ := real_of_le ((le_mABot (l := single l) (k := (0 : Fin 1)) hn wq
      q7.2.1.symm).trans_eq single_mABot)
    have q3' : dJ n b (N-o.1).toNNReal N.toNNReal l (o.2+1) = ((q1.reward:ℝ):WithBot ℝ) := q3
    rw [q3',q6,← hv] at hJ
    have : v ≤ (q1.reward:ℝ) + q4.reward + s := by exact_mod_cast hJ
    rw [mJVal,← hv,q8]
    push_cast
    change v - _ ≤ s
    linarith
  rw [Whole] at wp wq
  rw [hN] at wp wq p10 q10
  rw [hR] at p9 q9 p10 q10 p11 q11
  rw [hz] at p11 q11
  exact ⟨hP,hA,hJ,k,p1.join p4,q1.join q4,wp,wq,p7.2.1.symm,q7.2.1,p9,q9,
    by rw [p10,q10]; exact hap,by rw [p10]; exact p3.symm,by rw [q10]; exact q3.symm,
    by rw [p11]; exact p6.symm,by rw [q11]; exact q6.symm,tA,tJ⟩

end TetrominoDeposition.Exchange
