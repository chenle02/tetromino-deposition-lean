/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Scores (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSplice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {m n : Counts} {v h C C₁ C₂ : ℝ} {p q : History} {a b : Layer}
  {A : Ordered.Offers}

def listOf (d : Data) (J : Bool) := if J then d.list else ⟨1,one_pos,fun _ => d.list.j,fun _ => 0,d.list.j⟩

def values (m : Counts) (H : Time) (A : Ordered.Offers) : Set ℝ :=
  {x | ∃ p, path m (pre H) (pre 0) p ∧ ∃ i, p.start = A.site i ∧ x = A.offer i + pay p}

def maximum (m : Counts) (H : Time) (A : Ordered.Offers) := sSup (values m H A)

lemma totals_finite (hm : good m) (A : Ordered.Offers) (H : Time) :
    (values m H A).Finite := by
  apply (Set.finite_iUnion (fun i =>
    (Anchor.paths_finite hm (pre H) (pre 0) (A.site i)).image (fun p => A.offer i + pay p))).subset
  rintro r ⟨p,hp,i,hj,rfl⟩
  exact mem_iUnion.mpr ⟨i,p,⟨hp,hj⟩,rfl⟩

lemma totals_max (hm : good m) (A : Ordered.Offers) (H : Time) :
    IsGreatest (values m H A) (maximum m H A) := by
  let i : Fin A.size := ⟨0,A.nonempty⟩
  obtain ⟨p,hp,hi⟩ := Anchor.path_exists hm (spans H) (A.site i)
  have he : (values m H A).Nonempty := ⟨_,p,hp,i,hi,rfl⟩
  exact he.isGreatest_csSup (totals_finite hm A H)

lemma ticket_iff :
    scored (Free A.site A.offer) p h ↔ ∃ i, p.start = A.site i ∧ h = A.offer i + pay p := by
  constructor
  · rintro ⟨v,⟨s,t,⟨k,hs,ho⟩,ht,hv⟩,ha⟩
    have : (0:ℝ) = t := WithBot.coe_injective ht
    exact ⟨k,hs.symm,by rw [ha,hv,← this,add_zero,ho]⟩
  rintro ⟨k,hs,ha⟩
  exact ⟨_,⟨_,0,⟨k,hs.symm,rfl⟩,rfl,(add_zero _).symm⟩,ha⟩

def nearList (d : Data) (n : Counts) (A : Ordered.Offers) (s : ℝ) (p : History) :=
  path n (pre d.H) (pre 0) p ∧ ∃ a, (∃ i, p.start = A.site i ∧ a = A.offer i + pay p) ∧
    maximum n d.H A - a ∈ Icc 0 s

lemma near_iff {d : Data} {J : Bool} (hn : good n) :
    d.near n J h p ↔ nearList d n (listOf d J) h p := by
  have he : d.offers J = Free (listOf d J).site (listOf d J).offer := by cases J <;> rfl
  have ht : Upright.totals n (pre d.H) (pre 0) (d.offers J) = values n d.H (listOf d J) := by
    ext a
    simp only [Upright.totals, values, mem_ofPred_eq, he, ticket_iff]
  have hb := totals_max hn (listOf d J) d.H
  rw [Data.near, contender,ht,he]
  constructor
  · rintro ⟨hp,a,M,ht',hm,ha⟩
    have hi := ticket_iff.mp ht'
    rw [hm.unique hb] at ha
    exact ⟨hp,a,hi,sub_nonneg.mpr (hb.2 ⟨_,hp,hi⟩),ha⟩
  rintro ⟨hp,a,hi,-,ha⟩
  exact ⟨hp,a,_,ticket_iff.mpr hi,hb,ha⟩

def start (Q : Box) := pre Q.d.H
def stop := pre 0
def front (Q : Box) (p : History) (a : Layer) := p.restrict Q.start a
def back (p : History) (b : Layer) := p.restrict b stop

def centreCost (Q : Box) (m : Counts) (v : ℝ) (A : Ordered.Offers) : ℝ :=
  maximum m Q.d.H A - v * Q.d.H

def sides (Q : Box) (m : Counts) (v : ℝ) (A : Ordered.Offers)
    (i : Fin A.size) (l r : History) :=
  Q.centreCost m v A - A.offer i + cost v l + cost v r

lemma deficit (hp : path n Q.start stop p) (i : Fin A.size) (v : ℝ) :
    maximum m Q.d.H A - (A.offer i + pay p) =
    Q.centreCost m v A - A.offer i + cost v p := by
  unfold centreCost cost History.duration
  rw [hp.2.1,hp.2.2]
  simp only [stop,start,pre,time,Shells.before,ofLex_toLex,NNReal.coe_zero]
  ring

lemma nonneg (hm : good m) (hp : path m Q.start stop p)
    {i : Fin A.size} (hi : p.start = A.site i) (v : ℝ) :
    0 ≤ Q.centreCost m v A - A.offer i + cost v p := by
  rw [← deficit hp]
  exact sub_nonneg.mpr (le_csSup (totals_finite hm A _).bddAbove ⟨_,hp,i,hi,rfl⟩)

lemma bridge_bound (hm : good m) (hl : path m Q.start a p) (hr : path m b stop q)
    {i : Fin A.size} (hi : p.start = A.site i)
    (hlink : Q.link m v C a p.finish b q.start) :
    -(C*Q.B) ≤ Q.sides m v A i p q := by
  obtain ⟨u,hu,he,hf,hcost,_⟩ := hlink
  obtain ⟨w,hw,hs,_,_,_,hc⟩ := splice hl hu hr he.symm hf v
  have h₁ := nonneg hm hw (hs.trans hi) v
  unfold sides
  linarith

/-- Old links suffice to bound any unchanged pair of ends, even
when their intervening path is in the new system. -/
structure Reference (Q : Box) (m n : Counts) (A : Ordered.Offers) (v C₁ C₂ : ℝ) (p : History)
    (i : Fin A.size) : Prop where
  old : path m Q.start stop p
  left_old : path m Q.start Q.left (Q.front p Q.left)
  right_old : path m Q.right stop (back p Q.right)
  left_new : path n Q.start Q.left (Q.front p Q.left)
  right_new : path n Q.right stop (back p Q.right)
  begin_eq : (Q.front p Q.left).start = A.site i
  end_eq : (Q.front p Q.left).finish = p.site Q.left
  upper : Q.sides m v A i (Q.front p Q.left) (back p Q.right) ≤ (1+C₁)*Q.B
  links : ∀ c x, Q.point 1 c x →
    Q.link m v C₂ Q.left (p.site Q.left) c x ∧ Q.link m v C₂ c x Q.right (p.site Q.right)

lemma Reference.lower {i j : Fin A.size} (hw : Q.Reference m n A v C₁ C₂ p i)
    (hm : good m) {f : Counts} (hq : path f Q.start stop q)
    (hj : q.start = A.site j) (hf : Q.Framed) (ha : Q.point 1 a (q.site a))
    (hb : Q.point 1 b (q.site b)) (hl : path m Q.start a (Q.front q a))
    (hr : path m b stop (back q b)) :
    -(C₂*Q.B) ≤ Q.sides m v A j (Q.front q a) (back p Q.right) ∧
    -(C₂*Q.B) ≤ Q.sides m v A i (Q.front p Q.left) (back q b) := by
  obtain ⟨_,_,he,hs,_⟩ := cut_path hq ha.1 (hf.on ha)
  refine ⟨bridge_bound hm hl hw.right_old (hs.trans hj) ?_,
    bridge_bound hm hw.left_old hr hw.begin_eq ?_⟩
  · unfold front
    rw [he]
    exact (hw.links _ _ ha).2
  · rw [hw.end_eq]
    exact (hw.links _ _ hb).1

lemma score_split {f : Counts} (hq : path f Q.start stop q) (hf : Q.Framed)
    (ha : Q.point 1 a (q.site a)) (hb : Q.point 1 b (q.site b)) (hab : a ≤ b)
    (j : Fin A.size) (v : ℝ) :
    maximum m Q.d.H A - (A.offer j + pay q) =
      Q.sides m v A j (Q.front q a) (back q b) + cost v (q.restrict a b) := by
  rw [deficit hq j v,cost_split hq ha.1 hb.1 (hf.on ha).1 hab (hf.on hb).2]
  unfold sides front back
  ring

def increase (C₁ C₂ C₃ : ℝ) := 1+C₁+2*C₂+C₃

lemma Reference.max_bound {i : Fin A.size} (hw : Q.Reference m n A v C₁ C₂ p i)
    (hm : good m) (hn : good n) (hf : Q.Framed) (ho : Q.Outside m n)
    (hc : 0 ≤ increase C₁ C₂ C * Q.B)
    (hpass : ∀ a b q, path n a b q → Q.point 1 a q.start → Q.point 1 b q.finish →
      -(C * Q.B) ≤ cost v q) :
    maximum n Q.d.H A ≤ maximum m Q.d.H A + increase C₁ C₂ C * Q.B := by
  have hM := totals_max hn A Q.d.H
  obtain ⟨q,hq,j,hj,he'⟩ := hM.1
  rw [he']
  rcases (Q.visits q).eq_empty_or_nonempty with hx|hx
  · have hq' := outside_path hn.1 hm.1 ho.symm hq hx
    have hu : A.offer j + pay q ≤ maximum m Q.d.H A :=
      le_csSup (totals_finite hm A _).bddAbove ⟨q,hq',j,hj,rfl⟩
    exact hu.trans (le_add_of_nonneg_right hc)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := extrema hn.1 hf hq hx
  obtain ⟨h₁,h₂,hab,h₃,h₄⟩ := outer hn.1 hm.1 hf ho.symm hq ha hb
  obtain ⟨hl,hr⟩ := hw.lower hm hq hj hf h₁ h₂ h₃ h₄
  have hmid := restrict_across hq.1 h₁.1 h₂.1
    ⟨hq.2.1.trans_le (hf.on h₁).1,hab,(hf.on h₂).2.trans_eq hq.2.2.symm⟩
  have hem : (q.restrict a (after (time b))).finish = q.site (after (time b)) :=
    site_piece hq.1.2.2.2.1 ⟨hab,le_rfl⟩
  have hcost := hpass _ _ _ hmid h₁ (by rw [hem];exact h₂)
  have hscore := score_split (m := m) hq hf h₁ h₂ hab j v
  have hu := hw.upper
  unfold sides at hscore hu hl hr
  unfold increase
  linarith

end TetrominoDeposition.Sh.Upright.Refill.Box
