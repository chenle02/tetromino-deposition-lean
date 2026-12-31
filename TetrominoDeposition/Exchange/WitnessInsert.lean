/-
Le Chen. Deterministic part. An inserted meeting: the two rightmost winners after the
insertion give a price with strict labels and small slacks before it. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessSteps
public import TetrominoDeposition.Exchange.WinnersMeet
public import TetrominoDeposition.Exchange.PriceTable.InsertRouteEq
public import TetrominoDeposition.Exchange.PriceTable.InsertGood

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable
open Graphical (Counts Marks good Time Route cover ring)
open Ages.Insert (addRing addBit)

variable {n : Counts} {b : Cell.Bits} {r hor : Time} {l : Ordered.Offers} {o : Cut}
  {x y z : ℤ} {ρ : ℝ}

/-! ### Winning sites by values -/

lemma value_le (hn : good n) (h : r ≤ hor) (y : ℤ) :
    dA n b r hor l y + hMax n b r y ≤ mABot n b hor l := by
  by_cases hb : dA n b r hor l y = ⊥
  · rw [hb,WithBot.bot_add]; exact bot_le
  obtain ⟨k,p,h1,h2⟩ := dA_attained hn h hb
  obtain ⟨q,x,h3,h4⟩ := exit_attained hn b r y
  obtain ⟨w1,w2,-⟩ := join_at h1 h3
  refine le_trans (le_of_eq ?_) (le_mABot (l := l) hn (whole_iff.mpr w1.1) w1.2.1.symm)
  rw [h2,h4,w2,← WithBot.coe_add]
  congr 1
  push_cast
  ring

lemma win_value (hn : good n) (h : r ≤ hor) :
    y ∈ winSitesA n b hor l r ↔ dA n b r hor l y + hMax n b r y = mABot n b hor l := by
  constructor
  · rintro ⟨k,x,e⟩
    refine le_antisymm (value_le hn h y) ?_
    rw [← e,add_right_comm]
    exact add_le_add (Finset.le_sup (f := fun k : Fin l.size =>
      ((l.offer k:ℝ):WithBot ℝ) + pval n b r hor y (l.site k)) (Finset.mem_univ k))
      (pval_le_sMax hn x y)
  · intro e
    have hb : dA n b r hor l y ≠ ⊥ := fun h0 => by
      rw [h0,WithBot.bot_add] at e
      exact mABot_ne_bot_of_good hn l e.symm
    obtain ⟨k,p,h1,h2⟩ := dA_attained hn h hb
    obtain ⟨x,hx⟩ := sMax_attained (b := b) (hor := r) hn y
    refine ⟨k,x,le_antisymm ?_ ?_⟩
    · rw [← e,add_right_comm]
      exact add_le_add (Finset.le_sup (f := fun k : Fin l.size =>
        ((l.offer k:ℝ):WithBot ℝ) + pval n b r hor y (l.site k)) (Finset.mem_univ k))
        (pval_le_sMax hn x y)
    · rw [← e,add_right_comm,← hx,h2,WithBot.coe_add]
      exact add_le_add (add_le_add le_rfl (reward_le_pval hn h h1)) le_rfl

/-- The rightmost winner in values: equality there and a strict loss to the right. -/
lemma rightmost (hn : good n) (h : r ≤ hor) (hz : posA n b hor l r = z) :
    dA n b r hor l z + hMax n b r z = mABot n b hor l ∧
      dA n b r hor l (z+1) + hMax n b r (z+1) < mABot n b hor l := by
  have hf := winSitesA_finite_of_good (b := b) hn h l
  have hm : z ∈ winSitesA n b hor l r := hz ▸
    Int.csSup_mem (winSitesA_nonempty_of_good (b := b) hn h l) hf.bddAbove
  refine ⟨(win_value hn h).mp hm,(value_le hn h _).lt_of_ne fun e => ?_⟩
  have h1 : z+1 ≤ posA n b hor l r := le_csSup hf.bddAbove ((win_value hn h).mpr e)
  omega

/-! ### One launch E at the cut -/

/-- Only the launches that cover the site matter for the window of a route. -/
lemma route_window {m : Marks} {s : Time} {w w' : Set Time} {cs : List ℤ} {q : ℤ}
    (hw : ∀ v, cover n m x v → (v ∈ w ↔ v ∈ w')) (h : Route n m s x w cs y q) :
    Route n m s x w' cs y q := by
  cases h with
  | stop h => exact .stop fun u hu hc => h u ((hw u hc).mpr hu) hc
  | @step x w u a g c rest y z hu hf hit hl hr ht =>
    exact .step ((hw u ⟨a,g,hf,hit⟩).mp hu) hf hit
      (fun v hv hc => hl v ((hw v hc).mpr hv) hc) hr ht

lemma cover_site (hc : cover n (Cell.marks b) x r) : ring n x r := by
  obtain ⟨a,g,⟨h1,rfl⟩,h2⟩ := hc
  have h3 : x - a ∈ Graphical.footprint (Cell.cell (b (a,Function.leftLim (n a) r))) := h2
  rw [(Cell.cell_data _).1,Finset.mem_singleton] at h3
  rwa [show x = a by omega]

lemma ioo_iff {v : Time} (hv : v ≠ r) : v ∈ Ioc 0 r ↔ v ∈ Ioo 0 r :=
  ⟨fun h => ⟨h.1,h.2.lt_of_ne hv⟩,fun h => ⟨h.1,h.2.le⟩⟩

/-- Before the insertion both systems have the same routes. -/
lemma route_before (hn : good n) (hq : ∀ a, ¬ring n a r) {cs : List ℤ} {q : ℤ} :
    Route (addRing z r n) (Cell.marks (addBit z (n z r) true b)) 0 x (Ioo 0 r) cs y q ↔
      Route n (Cell.marks b) 0 x (Ioc 0 r) cs y q := by
  rw [InsertRouteEq.route_transfer_iff (b := b) (z := z) (u := r) hn.1 (Ioo 0 r) 0
    (fun v hv => ⟨hv.1,hv.2.ne⟩) (fun v hv => hv) (fun v hv u hu => ⟨hu.1,hu.2.trans hv.2⟩)]
  have h (v : Time) (hc : cover n (Cell.marks b) x v) : v ∈ Ioo 0 r ↔ v ∈ Ioc 0 r :=
    (ioo_iff fun e => hq x (by rw [← e]; exact cover_site hc)).symm
  exact ⟨route_window h,route_window fun v hc => (h v hc).symm⟩

lemma ring_new (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ring n a r) {a : ℤ} :
    ring (addRing z r n) a r ↔ a = z := by
  have h1 : Function.leftLim (addRing z r n a) r = Function.leftLim (n a) r := by
    rw [Ages.Insert.left_add hn.1 hr]; simp
  have h2 : Function.leftLim (n a) r = n a r :=
    le_antisymm ((hn.1 a).2.1.leftLim_le le_rfl) (not_lt.mp fun h => hq a ⟨hr,h⟩)
  unfold Graphical.ring
  rw [h1,h2]
  by_cases h : a = z <;> simp [addRing,h,hr]

/-- The inserted launch is an E at z. -/
lemma fires_new (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ring n a r) :
    Graphical.fires (addRing z r n) (Cell.marks (addBit z (n z r) true b)) z r (Cell.cell true) := by
  refine ⟨(ring_new hn hr hq).mpr rfl,?_⟩
  have h2 : Function.leftLim (n z) r = n z r :=
    le_antisymm ((hn.1 z).2.1.leftLim_le le_rfl) (not_lt.mp fun h => hq z ⟨hr,h⟩)
  have h1 : Function.leftLim (addRing z r n z) r = n z r := by
    rw [Ages.Insert.left_add hn.1 hr,h2]; simp
  rw [h1]
  simp [Cell.marks,addBit]

/-- Away from the launch the continuation does not change. -/
lemma cont_other (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ring n a r) (hy : y ≠ z) :
    cont (addRing z r n) (addBit z (n z r) true b) r y = cont n b r y := by
  have hg := InsertChain.good_addRing (z := z) hn hr hq
  have h (v : Time) (hc : cover (addRing z r n) (Cell.marks (addBit z (n z r) true b)) y v) :
      v ∈ Ioc 0 r ↔ v ∈ Ioo 0 r :=
    ioo_iff fun e => hy ((ring_new hn hr hq).mp (by have h5 := cover_site hc; rwa [e] at h5))
  apply le_antisymm
  · obtain ⟨cs,x,q,h1,h2⟩ := cont_route hg (addBit z (n z r) true b) r y
    rw [h2]
    exact le_cont hn ((route_before hn hq).mp (route_window h h1))
  · obtain ⟨cs,x,q,h1,h2⟩ := cont_route hn b r y
    rw [h2]
    exact le_cont hg (route_window (fun v hc => (h v hc).symm) ((route_before hn hq).mpr h1))

/-- At the launch a stay gains one. -/
lemma cont_stay (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ring n a r) :
    cont n b r z + 1 ≤ cont (addRing z r n) (addBit z (n z r) true b) r z := by
  obtain ⟨cs,x,q,h1,h2⟩ := cont_route hn b r z
  obtain ⟨c1,c2,c3⟩ := Cell.cell_data true
  have c4 : (0:ℤ) ∈ Graphical.readers (Cell.cell true) := by rw [c2]; simp
  have h3 := (route_before (z := z) hn hq).mpr h1
  have h4 := Route.step (s := 0) (x := z) (w := Ioc 0 r) (u := r) (a := z) ⟨hr,le_rfl⟩
    (fires_new (b := b) hn hr hq) (by rw [c1]; simp) (fun v hv _ => hv.2) c4
    (by rw [add_zero]; exact h3)
  have h5 := le_cont (InsertChain.good_addRing (z := z) hn hr hq) h4
  rw [sub_self,c3 0 c4,ite_eq_left rfl] at h5
  rw [h2]
  push_cast at h5
  linarith

/-- At the launch the gain is at most one above the best neighbour. -/
lemma cont_launch (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ring n a r)
    (hρ : ∀ c : ℤ, |c| ≤ 1 → cont n b r (z+c) ≤ cont n b r z + ρ) :
    cont (addRing z r n) (addBit z (n z r) true b) r z ≤ cont n b r z + (1+ρ) := by
  obtain ⟨cs,x,q,h1,h2⟩ := cont_route (InsertChain.good_addRing (z := z) hn hr hq) (addBit z (n z r) true b) r z
  obtain ⟨c1,c2,c3⟩ := Cell.cell_data true
  have hf := fires_new (z := z) (b := b) hn hr hq
  have hc : cover (addRing z r n) (Cell.marks (addBit z (n z r) true b)) z r :=
    ⟨z,_,hf,by rw [c1]; simp⟩
  rw [h2]
  cases h1 with
  | stop h => exact absurd hc (h r ⟨hr,le_rfl⟩)
  | @step _ _ u a g c rest _ v hu hf' hit hl hc' ht =>
    have hu' : u = r := le_antisymm hu.2 (hl r ⟨hr,le_rfl⟩ hc)
    subst hu'
    have ha : a = z := (ring_new hn hr hq).mp hf'.1
    subst ha
    have hg : g = Cell.cell true := hf'.2.symm.trans hf.2
    subst hg
    have h3 := le_cont hn ((route_before hn hq).mp ht)
    have h4 := c3 c hc'
    have h5 : |c| ≤ 1 := by
      rw [c2] at hc'
      simp only [ite_true,Finset.mem_insert,Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl <;> simp
    have h6 : ((Graphical.weight (Cell.cell true) (a-a) c:ℤ):ℝ) ≤ 1 := by
      rw [sub_self,h4]; split_ifs <;> simp
    push_cast
    linarith [hρ c h5]

/-- The arrivals at the cut do not see the launch. -/
lemma dA_insert (hn : good n) :
    dA (addRing z r n) (addBit z (n z r) true b) r hor l y = dA n b r hor l y := by
  unfold dA
  refine Finset.sup_congr rfl fun k _ => ?_
  have h : Cell.weightsAt (addRing z r n) (Cell.marks (addBit z (n z r) true b)) r hor y
      (l.site k) = Cell.weightsAt n (Cell.marks b) r hor y (l.site k) := by
    ext q
    refine exists_congr fun cs => ?_
    exact InsertRouteEq.route_transfer_iff hn.1 (Ioc r hor) r
      (fun v hv => ⟨bot_le.trans_lt hv.1,hv.1.ne'⟩) (fun v hv => hv)
      (fun v hv u hu => ⟨hu.1,hu.2.le.trans hv.2⟩)
  unfold pval Cell.passage
  rw [h]

/-! ### The price of an inserted meeting -/

/-- Values that favour z for the list and z+1 for the singleton leave room for a price. -/
lemma room {a j h₀ h₁ : ℝ} {u v : WithBot ℝ}
    (h1 : u + (h₁:WithBot ℝ) < ((a+h₀:ℝ):WithBot ℝ))
    (h2 : v + (h₀:WithBot ℝ) ≤ ((j+h₁:ℝ):WithBot ℝ)) :
    ∃ bp : ℝ, v + (bp:WithBot ℝ) < (a:WithBot ℝ) ∧ u < (j:WithBot ℝ) + (bp:WithBot ℝ) ∧
      a ≠ j+bp := by
  obtain ⟨L,U,hLU,hu,hv⟩ : ∃ L U : ℝ, L < U ∧ u ≤ ((j+L:ℝ):WithBot ℝ) ∧
      v ≤ ((a-U:ℝ):WithBot ℝ) := by
    cases u with
    | bot =>
      cases v with
      | bot => exact ⟨0,1,one_pos,bot_le,bot_le⟩
      | coe v => exact ⟨a-v-1,a-v,by linarith,bot_le,by simp⟩
    | coe u =>
      have h1' : u+h₁ < a+h₀ := by exact_mod_cast h1
      cases v with
      | bot => exact ⟨u-j,u-j+1,by linarith,by simp,bot_le⟩
      | coe v =>
        have h2' : v+h₀ ≤ j+h₁ := by exact_mod_cast h2
        exact ⟨u-j,a-v,by linarith,by simp,by simp⟩
  have key (t : ℝ) (h3 : L < t) (h4 : t < U) :
      v + (t:WithBot ℝ) < (a:WithBot ℝ) ∧ u < (j:WithBot ℝ) + (t:WithBot ℝ) := by
    constructor
    · refine (add_le_add_left hv _).trans_lt ?_
      rw [← WithBot.coe_add]
      exact WithBot.coe_lt_coe.mpr (by linarith)
    · refine hu.trans_lt ?_
      rw [← WithBot.coe_add]
      exact WithBot.coe_lt_coe.mpr (by linarith)
  by_cases h : a = j+(L+U)/2
  · obtain ⟨k1,k2⟩ := key ((2*L+U)/3) (by linarith) (by linarith)
    exact ⟨_,k1,k2,fun e => by linarith⟩
  · obtain ⟨k1,k2⟩ := key ((L+U)/2) (by linarith) (by linarith)
    exact ⟨_,k1,k2,h⟩

/-- An inserted meeting gives a price, and both slacks are at most 1+ρ. -/
theorem insert_price (hn : good n) (hr : 0 < r) (hrh : r < hor) (hq : ∀ a, ¬ring n a r)
    {z₀ : ℤ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ c : ℤ, |c| ≤ 1 → cont n b r (z₀+c) ≤ cont n b r z₀ + ρ)
    (hA : posA (addRing z₀ r n) (addBit z₀ (n z₀ r) true b) hor l r = o.2)
    (hJ : posJ (addRing z₀ r n) (addBit z₀ (n z₀ r) true b) hor l r = o.2+1) :
    (priceSet n b r hor l o).Nonempty ∧
      mABot n b hor l ≤ dA n b r hor l o.2 + hMax n b r o.2 + ((1+ρ:ℝ):WithBot ℝ) ∧
      mJBot n b hor l ≤ dJ n b r hor l (o.2+1) + hMax n b r (o.2+1) + ((1+ρ:ℝ):WithBot ℝ) := by
  set n' := addRing z₀ r n with hn'
  set b' := addBit z₀ (n z₀ r) true b with hb'
  have hg : good n' := InsertChain.good_addRing hn hr hq
  have up (y : ℤ) : cont n b r y ≤ cont n' b' r y := by
    by_cases h : y = z₀
    · subst h; linarith [cont_stay (z := y) (b := b) hn hr hq]
    · exact (cont_other hn hr hq h).ge
  have down (y : ℤ) : cont n' b' r y ≤ cont n b r y + (1+ρ) := by
    by_cases h : y = z₀
    · subst h; exact cont_launch hn hr hq hρ
    · rw [hn',hb',cont_other hn hr hq h]; linarith
  have eA (l' : Ordered.Offers) (y : ℤ) : dA n' b' r hor l' y = dA n b r hor l' y := dA_insert hn
  -- a maximum does not decrease, and is kept up to 1+ρ by the arrivals at its winner
  have slack {l' : Ordered.Offers} (hs : ∀ k, l'.site k = l.j ∨ ∃ k', l.site k' = l'.site k)
      {w : ℤ} (hw : dA n' b' r hor l' w + hMax n' b' r w = mABot n' b' hor l') :
      mABot n b hor l' ≤ dA n b r hor l' w + hMax n b r w + ((1+ρ:ℝ):WithBot ℝ) := by
    obtain ⟨x,v,-,h2,h3,h4⟩ := best_site hn hrh hs
    have h5 := value_le (l := l') (b := b') hg hrh.le x
    rw [eA,cont_coe hg] at h5
    rw [eA,cont_coe hg] at hw
    have h6 : ((v + cont n' b' r x:ℝ):WithBot ℝ) ≤ mABot n' b' hor l' := by
      rw [WithBot.coe_add]; exact (add_le_add h2 le_rfl).trans h5
    rw [h3,cont_coe hn]
    calc ((mAVal n b hor l':ℝ):WithBot ℝ) ≤ ((v + cont n' b' r x:ℝ):WithBot ℝ) :=
          WithBot.coe_le_coe.mpr (h4.trans (by linarith [up x]))
      _ ≤ dA n b r hor l' w + ((cont n' b' r w:ℝ):WithBot ℝ) := h6.trans hw.ge
      _ ≤ dA n b r hor l' w + ((cont n b r w + (1+ρ):ℝ):WithBot ℝ) :=
          add_le_add le_rfl (WithBot.coe_le_coe.mpr (down w))
      _ = _ := by rw [WithBot.coe_add,add_assoc]
  obtain ⟨a1,a2⟩ := rightmost hg hrh.le hA
  rw [← single_posA] at hJ
  obtain ⟨j1,-⟩ := rightmost hg hrh.le hJ
  have j2 := value_le (l := single l) (b := b') hg hrh.le o.2
  have sA := slack (l' := l) (fun k => .inr ⟨k,rfl⟩) a1
  have sJ := slack (l' := single l) (fun k => .inl rfl) j1
  rw [single_mABot,single_dA] at sJ
  refine ⟨?_,sA,sJ⟩
  rw [eA,cont_coe hg] at a1 a2 j1 j2
  rw [single_dA] at j1 j2
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (show dA n b r hor l o.2 ≠ ⊥ from fun e => by
    rw [e,WithBot.bot_add] at a1
    exact mABot_ne_bot_of_good hg l a1.symm)
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp (show dJ n b r hor l (o.2+1) ≠ ⊥ from fun e => by
    rw [e,WithBot.bot_add] at j1
    exact mABot_ne_bot_of_good hg (single l) j1.symm)
  rw [← a1,← ha,← WithBot.coe_add] at a2
  rw [← j1,← hj,← WithBot.coe_add] at j2
  obtain ⟨bp,k1,k2,k3⟩ := room a2 j2
  have hF : fArr n b r hor l bp o.2 = a := by
    unfold fArr; rw [← ha,max_eq_left k1.le]
  have hG : fArr n b r hor l bp (o.2+1) = ((j+bp:ℝ):WithBot ℝ) := by
    unfold fArr; rw [← hj,max_eq_right k2.le,WithBot.coe_add]
  refine ⟨bp,by rw [← ha]; exact k1,by rw [← hj]; exact k2,?_⟩
  have hu : uVal n b r hor l o bp = a := by simp [uVal,hF]
  have hw : wVal n b r hor l o bp = j+bp := by simp only [wVal,hG]; rfl
  rw [hu,hw]
  exact k3

end TetrominoDeposition.Exchange.Weights
