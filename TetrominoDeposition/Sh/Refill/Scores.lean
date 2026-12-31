/- Le Chen. R3. Replacing the middle. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Splice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {m n : Counts} {v h C C₁ C₂ : ℝ} {p q : History} {a b : Layer}
  {A : Sources}

def start (Q : Box) := pre Q.d.T
def stop := post 0
def front (Q : Box) (p : History) (a : Layer) := p.restrict Q.start a
def back (p : History) (b : Layer) := p.restrict b stop

def centreCost (Q : Box) (m : Counts) (v : ℝ) (A : Sources) : ℝ :=
  Vacancy.maximum m Q.d.T A - v * Q.d.T

def sides (Q : Box) (m : Counts) (v : ℝ) (A : Sources)
    (i : Fin A.size) (l r : History) :=
  Q.centreCost m v A - A.offer i + cost v l + cost v r

lemma deficit (hp : path n Q.start stop p) (i : Fin A.size) (v : ℝ) :
    Vacancy.maximum m Q.d.T A - (A.offer i + pay p) =
    Q.centreCost m v A - A.offer i + cost v p := by
  unfold centreCost cost History.duration
  rw [hp.2.1,hp.2.2]
  simp only [stop,post,start,pre,time,Shells.before,after,ofLex_toLex,NNReal.coe_zero]
  ring

lemma nonneg (hm : good m) (hp : path m Q.start stop p)
    {i : Fin A.size} (hi : p.start = A.site i) (v : ℝ) :
    0 ≤ Q.centreCost m v A - A.offer i + cost v p := by
  rw [← deficit hp]
  exact sub_nonneg.mpr (le_csSup (totals_finite hm A _ _).bddAbove ⟨_,hp,i,hi,rfl⟩)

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
structure Reference (Q : Box) (m n : Counts) (A : Sources) (v C₁ C₂ : ℝ) (p : History)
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
    Vacancy.maximum m Q.d.T A - (A.offer j + pay q) =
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
    Vacancy.maximum n Q.d.T A ≤ Vacancy.maximum m Q.d.T A + increase C₁ C₂ C * Q.B := by
  obtain ⟨M,hM⟩ := totals_max hn A (spans Q.d.T)
  have he : Vacancy.maximum n Q.d.T A = M := hM.csSup_eq
  obtain ⟨q,hq,j,hj,he'⟩ := hM.1
  rw [he,he']
  rcases (Q.visits q).eq_empty_or_nonempty with hx|hx
  · have hq' := outside_path hn.1 hm.1 ho.symm hq hx
    have hu : A.offer j + pay q ≤ Vacancy.maximum m Q.d.T A :=
      le_csSup (totals_finite hm A _ _).bddAbove ⟨q,hq',j,hj,rfl⟩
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

end TetrominoDeposition.Sh.Refill.Box
