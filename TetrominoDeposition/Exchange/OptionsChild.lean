/-
Le Chen. A failure at the large radius is still seen after new clocks in a
smaller cylinder. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsChildTarget
import TetrominoDeposition.Shells.Count.ReadWindow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

variable {N a t y V w b : ℝ} {Y : AxisZ} {f : Rewards} {j : Bool} {g : ℤ → ℤ → WithBot ℝ}
  {q : History}

/-- Finitely many paths of the cylinder, so finitely many scores. -/
lemma cylinder_scores (hy : Cutting Y) (hf : FiniteSearch Y) :
    {s | ∃ p, Scores (Interior.Confined a t y V Y) (pairPrice g) p s}.Finite := by
  have hw : {i : ℤ | i ∈ siteWindow y V}.Finite := by
    refine (Set.finite_Icc ⌈y-V⌉ ⌊y+V⌋).subset fun i hi => ?_
    have h := abs_le.mp (show |(i:ℝ)-y| ≤ V from hi)
    exact ⟨Int.ceil_le.mpr (by linarith [h.1]),Int.le_floor.mpr (by linarith [h.2])⟩
  have h : (⋃ i ∈ {i : ℤ | i ∈ siteWindow y V},
      {p : History | p.Across Y none (before a) (after (a+t)) ∧ p.start = i}).Finite :=
    hw.biUnion fun i _ => hf none _ _ i
  refine (h.image fun p : History => (g p.start p.finish).unbotD 0 + (p.reward:ℝ)).subset ?_
  rintro _ ⟨p,⟨hp,hc⟩,r,hr,rfl⟩
  refine ⟨p,mem_iUnion₂.mpr ⟨p.start,?_,hp,rfl⟩,?_⟩
  · have hi : p.site p.first = p.start := (Diameter.splice_start hy hp.1).symm
    exact hi ▸ hc p.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  · simp only [show g p.start p.finish = ↑r from hr,WithBot.unbotD_coe]

/-- A path of the cylinder and the two best outer pieces make a path of the slab. -/
lemma cylinder_le (hy : Cutting Y) (hg : PricesAt N a t Y f j g) {m u : ℝ}
    (hm : Maximum (whole N Y) (price f j) ↑m) {p : History}
    (hp : Scores (Interior.Confined a t y V Y) (pairPrice g) p u) : u ≤ m := by
  obtain ⟨⟨hp,-⟩,r,hr,rfl⟩ := hp
  obtain ⟨A,Z,hA,hZ,he⟩ := hg p.start p.finish
  have h : A + Z = ↑r := he.symm.trans hr
  obtain ⟨x,z,rfl,rfl,hxz⟩ := WithBot.add_eq_coe.mp h
  obtain ⟨⟨p₁,⟨h1,e1⟩,_,⟨s₁,s₂,k1,k2,rfl⟩,hx⟩,-⟩ := Diameter.maximum_iff.mp hA
  obtain ⟨⟨p₂,⟨h2,e2⟩,_,⟨s₃,s₄,k3,k4,rfl⟩,hz⟩,-⟩ := Diameter.maximum_iff.mp hZ
  have z2 : (0:ℝ) = s₂ := WithBot.coe_injective k2
  have z3 : (0:ℝ) = s₃ := WithBot.coe_injective k3
  obtain ⟨q,c1,c2,c3,c4⟩ := Diameter.splice_join hy h1 hp h2 e1 e2.symm
  have := (Diameter.maximum_iff.mp hm).2 q (s₁+s₄+q.reward)
    ⟨c1,_,⟨s₁,s₄,c2.symm ▸ k1,c3.symm ▸ k4,rfl⟩,rfl⟩
  rw [c4] at this
  push_cast at this
  linarith

/-- The piece of a whole path in the cylinder has at most its slack. -/
lemma cylinder_piece (hy : Cutting Y) (hf : FiniteSearch Y) (h0 : 0 ≤ a) (h1 : a+t ≤ N)
    (ht : a ≤ a+t) (hg : PricesAt N a t Y f j g) (hV : w ≤ V)
    (hq : Contender (whole N Y) (price f j) b q) (hs : StaysIn a t y w q) :
    ∃ p, (Contender (Interior.Confined a t y V Y) (pairPrice g) b p ∧
        p.Confined none (siteWindow y w)) ∧
      (∀ c, IsLayer none c → time c ∈ Icc a (a+t) → p.On none c) ∧
      ∀ c, p.On none c → time c ∈ Icc a (a+t) ∧ q.On none c ∧ p.site c = q.site c := by
  obtain ⟨_,⟨m,_,hm,⟨hw,_,⟨s₀,t₀,k1,k2,rfl⟩,rfl⟩,rfl⟩,hd⟩ := hq
  have i1 : IsLayer none (before a) := .inl rfl
  have i2 : IsLayer none (after (a+t)) := .inr (.inl rfl)
  have hin : q.Within (before a) (after (a+t)) :=
    ⟨hw.2.1.trans_le (Selected.before_mono h0),window_start ht,
      (Selected.after_mono h1).trans_eq hw.2.2.symm⟩
  obtain ⟨hp,hps⟩ := hy.1 q none hw.1 _ _ i1 i2 hin
  obtain ⟨o1,o2,o3,o4,o5,o6⟩ := Diameter.splice_outer hy hw i1 i2 hin
  obtain ⟨-,z1,z2⟩ := Diameter.splice_restrict hy hw.1 i1 i2 hin
  have hr := Diameter.splice_reward hy hw.1 i1 i2 hin
  have hon (c : Layer) (hc : (q.restrict (before a) (after (a+t))).On none c) :
      time c ∈ Icc a (a+t) ∧ q.On none c ∧
        (q.restrict (before a) (after (a+t))).site c = q.site c := by
    obtain ⟨l,c1,c2⟩ := hc
    exact ⟨⟨Interior.time_mono c1,Interior.time_mono c2⟩,
      ⟨l,hin.1.trans c1,c2.trans hin.2.2⟩,hps c ⟨c1,c2⟩⟩
  have hcw : (q.restrict (before a) (after (a+t))).Confined none (siteWindow y w) := by
    intro c hc
    obtain ⟨c1,c2,c3⟩ := hon c hc
    rw [c3]
    exact hs c c2 c1
  have hP : Interior.Confined a t y V Y (q.restrict (before a) (after (a+t))) :=
    ⟨hp,fun c hc => (show |_| ≤ _ from hcw c hc).trans hV⟩
  -- the price of its ends
  obtain ⟨A,Z,hA,hZ,he⟩ := hg (q.site (before a)) (q.site (after (a+t)))
  have sA : Scores (Into Y a (q.site (before a))) (Faces (f j).1 free)
      (q.restrict q.first (before a)) (s₀+0+(q.restrict q.first (before a)).reward) :=
    ⟨⟨o1,o3⟩,_,⟨s₀,0,o2.symm ▸ k1,rfl,rfl⟩,rfl⟩
  have sZ : Scores (OutOf Y N (a+t) (q.site (after (a+t)))) (Faces free (f j).2)
      (q.restrict (after (a+t)) q.last) (0+t₀+(q.restrict (after (a+t)) q.last).reward) :=
    ⟨⟨o4,o5⟩,_,⟨0,t₀,rfl,o6.symm ▸ k2,rfl⟩,rfl⟩
  have fin {S : Set ℝ} {M : WithBot ℝ} {s : ℝ} (hM : Shells.Best S M) (h : s ∈ S) :
      ∃ x : ℝ, M = ↑x ∧ s ≤ x := by
    rcases hM with ⟨e,-⟩ | ⟨x,hx,rfl⟩
    · exact absurd h (e ▸ notMem_empty s)
    · exact ⟨x,rfl,hx.2 h⟩
  obtain ⟨x,rfl,hx⟩ := fin hA ⟨_,sA⟩
  obtain ⟨z,rfl,hz⟩ := fin hZ ⟨_,sZ⟩
  have hsc : Scores (Interior.Confined a t y V Y) (pairPrice g)
      (q.restrict (before a) (after (a+t)))
      (x+z+(q.restrict (before a) (after (a+t))).reward) := by
    refine ⟨hP,x+z,?_,rfl⟩
    change g _ _ = _
    rw [z1,z2,he]
    rfl
  obtain ⟨M,⟨p',hp'⟩,hM⟩ := (cylinder_scores hy hf).exists_maximalFor id _ ⟨_,_,hsc⟩
  have hmax : Maximum (Interior.Confined a t y V Y) (pairPrice g) ↑M :=
    Diameter.maximum_iff.mpr ⟨⟨p',hp'⟩,fun q' u hu => by
      by_contra! hh
      exact absurd (hM ⟨q',hu⟩ hh.le) (not_le.mpr hh)⟩
  have hle := cylinder_le hy hg hm hp'
  refine ⟨_,⟨(Diameter.contender_at hmax).mpr ⟨_,hsc,?_⟩,hcw⟩,
    fun c l hc => ⟨l,window_start hc.1,window_stop hc.2⟩,hon⟩
  have hr' : (q.reward:ℝ) = (q.restrict q.first (before a)).reward +
      (q.restrict (before a) (after (a+t))).reward +
      (q.restrict (after (a+t)) q.last).reward := by exact_mod_cast hr
  linarith

/-- X08, M8, the part without probability. -/
theorem childSupply : ChildSupply := by
  intro v N r W K C C₀ A D b u lo hi y' F X Y f L R i k s s' h hf a t y V w h' l e j g
    h0 h1 hal hah hl hV hC hL hR hg p q hp hq hps hqs hfail
  have hab := h.order
  have ht : a ≤ a+t := hal.trans (hab.trans hah)
  obtain ⟨_,⟨_,_,_,⟨hwp,_⟩,_⟩,_⟩ := id hp
  obtain ⟨_,⟨_,_,_,⟨hwq,_⟩,_⟩,_⟩ := id hq
  obtain ⟨⟨p₁,cp₁,kp₁,sp₁⟩,⟨p₂,cp₂,kp₂,sp₂⟩⟩ := keepSupply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ h j e p hp
  obtain ⟨⟨q₁,cq₁,kq₁,sq₁⟩,⟨q₂,cq₂,kq₂,sq₂⟩⟩ := keepSupply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ h j e q hq
  have onw {Z Z' : AxisZ} {p p' : History} (hp : whole N Z p) (hp' : whole N Z' p') (c : Layer) :
      p.On none c ↔ p'.On none c := (whole_on hp).trans (whole_on hp').symm
  -- the new paths stay in the test window
  have stay {p p' S : History} (hw : whole N X p) (hc : Contender (whole N Y) (price f j)
      (e + (2*D + 5*(C₀*b))) p') (hs : StaysIn a t y w p) (hS : StaysIn a t y w S)
      (k : ∀ c, p'.On none c → p'.site c = p.site c ∨
        (S.On none c ∧ p'.site c = S.site c) ∨ p'.site c ∈ siteWindow y' (C₀*W)) :
      StaysIn a t y w p' := by
    obtain ⟨_,⟨_,_,_,⟨hw',_⟩,_⟩,_⟩ := hc
    intro c hc ht
    rcases k c hc with k | ⟨k1,k⟩ | k
    · rw [k]; exact hs c ((onw hw hw' c).mpr hc) ht
    · rw [k]; exact hS c k1 ht
    · change |(p'.site c:ℝ)-y| ≤ w
      change |(p'.site c:ℝ)-y'| ≤ C₀*W at k
      linarith [abs_sub_le (p'.site c:ℝ) y' y]
  -- a failure on the layers where two new paths keep the old sites
  have side {p' q' : History} {J : Set Layer}
      (cp : Contender (whole N Y) (price f j) (e + (2*D + 5*(C₀*b))) p')
      (cq : Contender (whole N Y) (price f j) (e + (2*D + 5*(C₀*b))) q')
      (tp : StaysIn a t y w p') (tq : StaysIn a t y w q')
      (kp : ∀ c ∈ J, p.On none c → p'.site c = p.site c)
      (kq : ∀ c ∈ J, q.On none c → q'.site c = q.site c)
      (hJ : (∃ x z : ℝ, a ≤ x ∧ z ≤ a+t ∧ l ≤ z-x ∧ (∀ c, time c ∈ Ioo x z → c ∈ J) ∧
          ∀ c, time c ∈ Ioo x z → ¬ p.MeetsAt q none c) ∨
        ∃ c ∈ J, p.On none c ∧ q.On none c ∧ time c ∈ Icc a (a+t) ∧
          h' < |(p.site c:ℝ) - q.site c|) :
      PriceFail a t y V w (e + (2*D + 5*(C₀*b))) h' l (pairPrice g) Y := by
    obtain ⟨P,hP,nP,oP⟩ := cylinder_piece h.cutY hf h0 h1 ht hg hV cp tp
    obtain ⟨Q,hQ,nQ,oQ⟩ := cylinder_piece h.cutY hf h0 h1 ht hg hV cq tq
    obtain ⟨_,⟨_,_,_,⟨wp,_⟩,_⟩,_⟩ := cp
    obtain ⟨_,⟨_,_,_,⟨wq,_⟩,_⟩,_⟩ := cq
    refine ⟨P,Q,hP,hQ,?_⟩
    rintro ⟨hc,hm⟩
    rcases hJ with ⟨x,z,hx,hz,hxz,hin,hno⟩ | ⟨c,hcJ,op,oq,hct,hd⟩
    · obtain ⟨c,hct,o1,o2,he⟩ := hm x z hx hz hxz
      obtain ⟨-,o1,e1⟩ := oP c o1
      obtain ⟨-,o2,e2⟩ := oQ c o2
      have o1 := (onw hwp wp c).mpr o1
      have o2 := (onw hwq wq c).mpr o2
      refine hno c hct ⟨o1,o2,?_⟩
      rw [← kp c (hin c hct) o1,← kq c (hin c hct) o2,← e1,← e2,he]
    · have r1 := nP c op.1 hct
      have r2 := nQ c op.1 hct
      have := hc c r1 r2
      rw [(oP c r1).2.2,(oQ c r2).2.2,kp c hcJ op,kq c hcJ oq] at this
      exact absurd hd (not_lt.mpr this)
  have left := side (J := Iic (before lo)) cp₁ cq₁ (stay hwp cp₁ hps hR sp₁) (stay hwq cq₁ hqs hR sq₁)
    (fun c hc o => kp₁ c ⟨hwp.2.1.symm.trans_le o.2.1,hc⟩)
    (fun c hc o => kq₁ c ⟨hwq.2.1.symm.trans_le o.2.1,hc⟩)
  have right := side (J := Ici (after hi)) cp₂ cq₂ (stay hwp cp₂ hps hL sp₂) (stay hwq cq₂ hqs hL sq₂)
    (fun c hc o => kp₂ c ⟨hc,o.2.2.trans_eq hwp.2.2⟩)
    (fun c hc o => kq₂ c ⟨hc,o.2.2.trans_eq hwq.2.2⟩)
  rcases hfail with ⟨x,z,hx,hz,hxz,hno⟩ | ⟨c,op,oq,hct,hc | hc,hd⟩
  · rcases le_total (x+l) lo with hside | hside
    · refine left (.inl ⟨x,x+l,hx,by linarith,by linarith,fun c hc => ?_,
        fun c hc => hno c ⟨hc.1,by linarith [hc.2]⟩⟩)
      exact Prod.Lex.le_iff.mpr (.inl (show time c < lo from hc.2.trans_le hside))
    · refine right (.inl ⟨z-l,z,by linarith,hz,by linarith,fun c hc => ?_,
        fun c hc => hno c ⟨by linarith [hc.1],hc.2⟩⟩)
      exact Prod.Lex.le_iff.mpr (.inl (show hi < time c by linarith [hc.1]))
  · exact left (.inr ⟨c,hc,op,oq,hct,hd⟩)
  · exact right (.inr ⟨c,hc,op,oq,hct,hd⟩)

end TetrominoDeposition.Exchange
