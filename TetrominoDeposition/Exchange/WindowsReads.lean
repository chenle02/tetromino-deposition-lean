/-
Le Chen. Arrivals, exits and class maxima as best scores of paths about the cut.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsTarget
public import TetrominoDeposition.Exchange.PathMaxima
public import TetrominoDeposition.Exchange.PathShift
public import TetrominoDeposition.Shells.Interior.SpatialPath

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (good Time)

namespace Windows

variable {X Y : Cell.AxisZ} {p q : History} {a b : Layer} {d i j : ℤ} {r t u w c : ℝ}

lemma before_iff : before t ≤ before u ↔ t ≤ u := by
  rw [before,before,Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | h)
    exacts [le_of_lt h,h.1.le]
  · intro h
    rcases h.lt_or_eq with h | h
    exacts [.inl h,.inr ⟨h,le_rfl⟩]

lemma after_before : after t ≤ before u ↔ t < u := by
  rw [after,before,Prod.Lex.toLex_le_toLex]
  simp

/-- Move by r in time and read sites from d. -/
def place (r : ℝ) (d : ℤ) (p : History) : History := movePath r (Interior.shiftPath d p)

lemma place_site (e : Layer) : (place r d p).site (moveLayer r e) = p.site e - d := by
  rw [place,movePath_site,Interior.shift_site]

lemma place_finish : (place r d p).finish = p.finish - d := place_site _

lemma place_reward : (place r d p).reward = p.reward := by
  rw [place,movePath_reward,Interior.shift_reward]

lemma place_start : (place r d p).start = p.start - d := rfl

lemma place_undo : place (-r) (-d) (place r d p) = p := by
  have h : place (-r) (-d) (place r d p) =
      movePath (-r) (movePath r (Interior.shiftPath (-d) (Interior.shiftPath d p))) := by
    simp only [place,movePath,Interior.shiftPath,List.map_map]
    rfl
  rw [h,Interior.shift_undo,movePath_neg]

/-- Launches agree on a slab after the change of coordinates. -/
def Placed (r : ℝ) (d : ℤ) (a b : Layer) (X Y : Cell.AxisZ) : Prop :=
  ∀ t i e, a ≤ before t → after t ≤ b → (Launch Y (t+r) (i-d,e) ↔ Launch X t (i,e))

lemma Placed.symm (h : Placed r d a b X Y) :
    Placed (-r) (-d) (moveLayer r a) (moveLayer r b) Y X := by
  intro t i e ha hb
  have h1 : before t = moveLayer r (before (t+-r)) := by rw [moveLayer_before]; simp
  have h2 : after t = moveLayer r (after (t+-r)) := by rw [moveLayer_after]; simp
  rw [h1,moveLayer_le] at ha
  rw [h2,moveLayer_le] at hb
  simpa using (h (t+-r) (i- -d) e ha hb).symm

lemma place_across (hp : p.Across X none a b) (h : Placed r d a b X Y) :
    (place r d p).Across Y none (moveLayer r a) (moveLayer r b) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,rfl,rfl⟩ := hp
  refine ⟨⟨moveLayer_isLayer h1,moveLayer_isLayer h2,moveLayer_le.mpr h3,?_,?_,?_⟩,rfl,rfl⟩
  · refine List.pairwise_map.mpr (List.pairwise_map.mpr (h4.imp fun h => ?_))
    exact moveLayer_lt.mpr h
  · intro d' hd'
    obtain ⟨d₁,hd₁,rfl⟩ := List.mem_map.mp hd'
    obtain ⟨d₂,hd₂,rfl⟩ := List.mem_map.mp hd₁
    obtain ⟨ha,hb,c,hc,hr⟩ := h5 d₂ hd₂
    refine ⟨(Interior.shift_allowed d d₂).mpr ha,moveLayer_le.mpr hb,moveLayer r c,
      moveLayer_le.mpr hc,?_⟩
    rw [place_site]
    obtain ⟨t,e,hl,rfl,hpost,hz⟩ := required_ordinary.mp hr
    refine required_ordinary.mpr ⟨t+r,e,(h t _ e hc (hpost ▸ hb)).mpr hl,rfl,?_,?_⟩
    · change moveLayer r d₂.post = _
      rw [hpost,moveLayer_after]
    · change d₂.tag.map _ = _
      rw [hz]; rfl
  · intro a b z ha hb hr
    obtain ⟨t,e,hl,rfl,rfl,rfl⟩ := required_ordinary.mp hr
    have e1 : before t = moveLayer r (before (t+-r)) := by rw [moveLayer_before]; simp
    have e2 : after t = moveLayer r (after (t+-r)) := by rw [moveLayer_after]; simp
    rw [e1] at ha hl ⊢
    rw [e2] at hb ⊢
    rw [place_site] at hl ⊢
    have ha' := moveLayer_le.mp ha
    have hb' := moveLayer_le.mp hb
    have hl' : Launch X (t+-r) (p.site (before (t+-r)),e) :=
      (h (t+-r) _ e ha' hb').mp (by simpa using hl)
    obtain ⟨d₂,hd,hd1,hd2⟩ := h6 _ _ _ ha' hb'
      (required_ordinary.mpr ⟨t+-r,e,hl',rfl,rfl,rfl⟩)
    refine ⟨moveStep r (Interior.shiftDecision d d₂),
      List.mem_map_of_mem (List.mem_map_of_mem hd),?_,?_⟩
    · change moveLayer r d₂.post = _
      rw [hd1]
    · change d₂.tag.map _ = _
      rw [hd2]; rfl

variable {s : System}

/-- Paths of the system between two layers, read about the cut. -/
def Seg (s : System) (t u : ℝ) (i j : ℤ) (p : History) : Prop :=
  Endpoints s.axis none (before t) (before u) i j p

/-- The site i carries the offer c of the class J. -/
def Offered (s : System) (J : Bool) (i : ℤ) (c : ℝ) : Prop :=
  match J with
  | true => ∃ k : Fin s.list.size, s.list.site k = i + s.cut.2 ∧ c = s.list.offer k
  | false => i + s.cut.2 = s.list.j ∧ c = 0

abbrev past (s : System) : Cell.AxisZ := pastAxis s.counts s.bits

lemma placed (hs : s.Admissible) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest) :
    Placed s.rest s.cut.2 (before (t-s.rest)) (before (u-s.rest)) (past s) s.axis := by
  intro x i e h1 h2
  rw [before_iff] at h1
  rw [after_before] at h2
  have := hs.reads (x+s.rest) (i-s.cut.2) e (by linarith) (by linarith)
  rw [add_sub_cancel_right,sub_add_cancel] at this
  exact this

lemma seg_of_past (hs : s.Admissible) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest)
    (hp : Endpoints (past s) none (before (t-s.rest)) (before (u-s.rest)) i j p) :
    Seg s t u (i-s.cut.2) (j-s.cut.2) (place s.rest s.cut.2 p) := by
  obtain ⟨hp,rfl,rfl⟩ := hp
  have := place_across hp (placed hs ht hu)
  rw [moveLayer_before,moveLayer_before,sub_add_cancel,sub_add_cancel] at this
  exact ⟨this,rfl,place_finish⟩

lemma past_of_seg (hs : s.Admissible) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest)
    (hq : Seg s t u i j q) :
    ∃ p, Endpoints (past s) none (before (t-s.rest)) (before (u-s.rest))
      (i+s.cut.2) (j+s.cut.2) p ∧ p.reward = q.reward := by
  obtain ⟨hq,rfl,rfl⟩ := hq
  have h := (placed hs ht hu).symm
  rw [moveLayer_before,moveLayer_before,sub_add_cancel,sub_add_cancel] at h
  have := place_across hq h
  rw [moveLayer_before,moveLayer_before] at this
  refine ⟨_,⟨by simpa only [sub_eq_add_neg] using this,?_,?_⟩,place_reward⟩
  · rw [place_start]; ring
  · rw [place_finish]; ring

/-- Arrivals are at least the score of each path. -/
lemma le_arrival (hs : s.Admissible) (hu : 0 ≤ u) (hu' : u ≤ s.cut.1) {J : Bool}
    (ho : Offered s J i c) (hq : Seg s (-s.cut.1) (-u) i j q) :
    ((c+q.reward:ℝ):WithBot ℝ) ≤ s.arrival u J j := by
  have hr : 0 < s.rest := sub_pos.mpr hs.time.2
  obtain ⟨p,hp,he⟩ := past_of_seg hs le_rfl (by linarith) hq
  have e1 : -s.cut.1-s.rest = -((s.hor.toNNReal:Time):ℝ) := by
    rw [Real.coe_toNNReal _ (hs.time.1.trans hs.time.2).le,System.rest]; ring
  have e2 : -u-s.rest = -(((s.rest+u).toNNReal:Time):ℝ) := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  rw [e1,e2] at hp
  have h1 := reward_le_pval (b := s.bits) hs.good
    (Real.toNNReal_le_toNNReal (by rw [System.rest]; linarith)) hp
  rw [← he,← add_reward]
  cases J with
  | true =>
    obtain ⟨k,hk,rfl⟩ := ho
    refine le_trans ?_ (Finset.le_sup (f := fun k : Fin s.list.size =>
      ((s.list.offer k:ℝ):WithBot ℝ) + pval s.counts s.bits (s.rest+u).toNNReal
        s.hor.toNNReal (j+s.cut.2) (s.list.site k)) (Finset.mem_univ k))
    rw [hk]
    gcongr
  | false =>
    obtain ⟨hj,rfl⟩ := ho
    change _ ≤ pval _ _ _ _ _ _
    rw [← hj]
    simpa using h1

/-- A present arrival is attained. -/
lemma arrival_attained (hs : s.Admissible) (hu : 0 ≤ u) (hu' : u ≤ s.cut.1) {J : Bool}
    (hb : s.arrival u J j ≠ ⊥) :
    ∃ i c q, Offered s J i c ∧ Seg s (-s.cut.1) (-u) i j q ∧
      s.arrival u J j = ((c+q.reward:ℝ):WithBot ℝ) := by
  have hr : 0 < s.rest := sub_pos.mpr hs.time.2
  have e1 : -((s.hor.toNNReal:Time):ℝ) = -s.cut.1-s.rest := by
    rw [Real.coe_toNNReal _ (hs.time.1.trans hs.time.2).le,System.rest]; ring
  have e2 : -(((s.rest+u).toNNReal:Time):ℝ) = -u-s.rest := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have key (y : ℤ) (hy : pval s.counts s.bits (s.rest+u).toNNReal s.hor.toNNReal
      (j+s.cut.2) y ≠ ⊥) : ∃ q, Seg s (-s.cut.1) (-u) (y-s.cut.2) j q ∧
        pval s.counts s.bits (s.rest+u).toNNReal s.hor.toNNReal (j+s.cut.2) y =
          ((q.reward:ℝ):WithBot ℝ) := by
    obtain ⟨p,hp,he⟩ := pval_attained hs.good
      (Real.toNNReal_le_toNNReal (by rw [System.rest]; linarith)) hy
    rw [e1,e2] at hp
    have := seg_of_past hs le_rfl (by linarith) hp
    rw [add_sub_cancel_right] at this
    exact ⟨_,this,by rw [place_reward]; exact he⟩
  cases J with
  | true =>
    have : Nonempty (Fin s.list.size) := ⟨⟨0,s.list.nonempty⟩⟩
    obtain ⟨k,-,hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k : Fin s.list.size => ((s.list.offer k:ℝ):WithBot ℝ) + pval s.counts s.bits
        (s.rest+u).toNNReal s.hor.toNNReal (j+s.cut.2) (s.list.site k))
    change s.arrival u true j = _ at hk
    rw [hk] at hb ⊢
    obtain ⟨q,hq,he⟩ := key _ (fun h => hb (by rw [h]; rfl))
    exact ⟨_,_,q,⟨k,by ring,rfl⟩,hq,by rw [he]; rfl⟩
  | false =>
    obtain ⟨q,hq,he⟩ := key s.list.j hb
    exact ⟨_,0,q,⟨by ring,rfl⟩,hq,by rw [zero_add]; exact he⟩

/-- Exits are at least the reward of each path. -/
lemma le_exit (hs : s.Admissible) (hw : -s.cut.1 ≤ w) (hw' : w ≤ s.rest)
    (hq : Seg s w s.rest i j q) : ((q.reward:ℝ):WithBot ℝ) ≤ s.exit w i := by
  obtain ⟨p,hp,he⟩ := past_of_seg hs hw le_rfl hq
  have e1 : w-s.rest = -(((s.rest-w).toNNReal:Time):ℝ) := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have e2 : s.rest-s.rest = -((0:Time):ℝ) := by simp
  rw [e1,e2] at hp
  rw [← he]
  exact (reward_le_pval (b := s.bits) hs.good bot_le hp).trans (pval_le_sMax hs.good _ _)

/-- A present exit is attained. -/
lemma exit_attained (hs : s.Admissible) (hw : -s.cut.1 ≤ w) (hw' : w ≤ s.rest)
    (hb : s.exit w i ≠ ⊥) :
    ∃ j q, Seg s w s.rest i j q ∧ s.exit w i = ((q.reward:ℝ):WithBot ℝ) := by
  have e1 : -(((s.rest-w).toNNReal:Time):ℝ) = w-s.rest := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have e2 : -((0:Time):ℝ) = s.rest-s.rest := by simp
  obtain ⟨x,hx⟩ := sMax_attained (b := s.bits) (hor := (s.rest-w).toNNReal) hs.good (i+s.cut.2)
  change s.exit w i = _ at hx
  rw [hx] at hb ⊢
  obtain ⟨p,hp,he⟩ := pval_attained hs.good (zero_le : (0:Time) ≤ _) hb
  rw [e1,e2] at hp
  have := seg_of_past hs hw le_rfl hp
  rw [add_sub_cancel_right] at this
  exact ⟨_,_,this,by rw [place_reward]; exact he⟩

/-- The maximum of the class J with its missing value. -/
def top (s : System) : Bool → WithBot ℝ
  | true => mABot s.counts s.bits s.hor.toNNReal s.list
  | false => mJBot s.counts s.bits s.hor.toNNReal s.list

lemma ends (hs : s.Admissible) : -s.cut.1-s.rest = -((s.hor.toNNReal:Time):ℝ) ∧
    s.rest-s.rest = 0 := by
  rw [Real.coe_toNNReal _ (hs.time.1.trans hs.time.2).le,System.rest]
  constructor <;> ring

/-- Each path of the whole slab scores at most the class maximum. -/
lemma le_top (hs : s.Admissible) {J : Bool} (ho : Offered s J i c)
    (hq : Seg s (-s.cut.1) s.rest i j q) : ((c+q.reward:ℝ):WithBot ℝ) ≤ top s J := by
  obtain ⟨p,⟨hp,hi,-⟩,he⟩ := past_of_seg hs le_rfl le_rfl hq
  rw [(ends hs).1,(ends hs).2] at hp
  rw [← he]
  cases J with
  | true =>
    obtain ⟨k,hk,rfl⟩ := ho
    exact le_mABot hs.good hp (hk.trans hi.symm)
  | false =>
    obtain ⟨hj,rfl⟩ := ho
    have := le_mABot (l := single s.list) (k := (⟨0,one_pos⟩ : Fin 1)) hs.good hp
      (hj.symm.trans hi.symm)
    rw [single_mABot] at this
    exact this

/-- A present class maximum is attained. -/
lemma top_attained (hs : s.Admissible) {J : Bool} (hb : top s J ≠ ⊥) :
    ∃ i j c q, Offered s J i c ∧ Seg s (-s.cut.1) s.rest i j q ∧
      top s J = ((c+q.reward:ℝ):WithBot ℝ) := by
  have key {l : Ordered.Offers} (h : mABot s.counts s.bits s.hor.toNNReal l ≠ ⊥) :
      ∃ k j q, Seg s (-s.cut.1) s.rest (l.site k-s.cut.2) j q ∧
        mABot s.counts s.bits s.hor.toNNReal l = ((l.offer k+q.reward:ℝ):WithBot ℝ) := by
    obtain ⟨k,p,hp,hk,he⟩ := mABot_attained hs.good h
    unfold Whole at hp
    rw [← (ends hs).1,← (ends hs).2] at hp
    have := seg_of_past hs le_rfl le_rfl ⟨hp,rfl,rfl⟩
    rw [← hk] at this
    exact ⟨k,_,_,this,by rw [place_reward]; exact he⟩
  cases J with
  | true =>
    obtain ⟨k,j,q,hq,he⟩ := key hb
    exact ⟨_,j,_,q,⟨k,by ring,rfl⟩,hq,he⟩
  | false =>
    change mJBot _ _ _ _ ≠ ⊥ at hb
    rw [← single_mABot] at hb
    obtain ⟨k,j,q,hq,he⟩ := key hb
    rw [single_mABot] at he
    exact ⟨_,j,0,q,⟨by change s.list.j-s.cut.2+s.cut.2 = _; ring,rfl⟩,hq,he⟩

/-- As soon as a class has one path, `best` is its attained maximum. -/
lemma best_eq {J : Bool} (h : top s J ≠ ⊥) : top s J = ((s.best J:ℝ):WithBot ℝ) := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h
  cases J with
  | true => change mABot _ _ _ _ = ((mAVal _ _ _ _:ℝ):WithBot ℝ); rw [mAVal,← (show _ = mABot _ _ _ _ from hv)]; rfl
  | false => change mJBot _ _ _ _ = ((mJVal _ _ _ _:ℝ):WithBot ℝ); rw [mJVal,← (show _ = mJBot _ _ _ _ from hv)]; rfl

end Windows

end TetrominoDeposition.Exchange
