/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from Sh.Refill.Keep
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofScores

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

variable {Q : Box} {m n : Counts} {v h C₁ C₂ C₃ K : ℝ} {p q : History} {a b : Layer}
  {A : Ordered.Offers}

lemma reconstruct (hn : good n) (hl : path n Q.start a p) (hr : path n b stop q)
    {i : Fin A.size} (hi : p.start = A.site i)
    (hlink : Q.link n v C₃ a p.finish b q.start)
    (hs : Q.sides n v A i p q + C₃*Q.B ≤ K) :
    ∃ f, nearList Q.d n A K f ∧ f.restrict Q.start a = p ∧
      f.restrict b stop = q ∧ (f.restrict a b).Confined none {i | |(i : ℝ)-Q.b.2| ≤ C₃*Q.W} := by
  obtain ⟨u,hu,he,hf,hcost,hstay⟩ := hlink
  obtain ⟨w,hw,hstart,hw₁,hw₂,hw₃,hc⟩ := splice hl hu hr he.symm hf v
  refine ⟨w,⟨hw,_,⟨i,hstart.trans hi,rfl⟩,?_⟩,hw₁,hw₃,hw₂.symm ▸ hstay⟩
  rw [deficit hw i v]
  refine ⟨nonneg hn hw (hstart.trans hi) v,?_⟩
  unfold sides at hs
  linarith

def loss (C₁ C₂ C₃ : ℝ) := increase C₁ C₂ C₃ + 1 + C₁ + C₂ + C₃

lemma split_at (hq : path m Q.start stop q) (hf : Q.Framed)
    (ha : Q.point 1 a (q.site a)) (j : Fin A.size) (v : ℝ) :
    maximum m Q.d.H A - (A.offer j + pay q) =
      Q.sides m v A j (Q.front q a) (back q a) := by
  rw [deficit hq j v]
  unfold sides front back cost History.duration
  rw [pay_cut hq (on_path hq ha.1 (hf.on ha)),hq.2.1,hq.2.2]
  simp only [History.restrict]
  ring

lemma keep (hm : good m) (hn : good n) (hf : Q.Framed) (ho : Q.Outside m n)
    (hB : 0 < Q.B) (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (h₃ : C₂ ≤ C₃)
    {w : Bool → History}
    (hw : ∀ J, ∃ i, Q.Reference m n (listOf Q.d J) v C₁ C₂ (w J) i)
    (hpass : Q.Pass n v C₃ w) : Q.Keep m n (loss C₁ C₂ C₃) C₃ w := by
  have hc : 0 ≤ increase C₁ C₂ C₃ * Q.B := mul_nonneg (by unfold increase; linarith) hB.le
  intro J q h hq
  simp only [near_iff hn]
  obtain ⟨i,hi⟩ := hw J
  obtain ⟨hq,_,⟨j,hj,rfl⟩,_,hu⟩ := (near_iff hm).mp hq
  have hmax := hi.max_bound hm hn hf ho hc
    (fun a b q h ha hb => hpass.2 a b q h (.inl ⟨ha,hb⟩))
  constructor
  · intro hem
    have hnq := outside_path hm.1 hn.1 ho hq hem
    refine ⟨hnq,_,⟨j,hj,rfl⟩,?_,?_⟩
    · rw [deficit hnq j v]
      exact nonneg hn hnq hj v
    · have hb : increase C₁ C₂ C₃ * Q.B ≤ loss C₁ C₂ C₃ * Q.B :=
        mul_le_mul_of_nonneg_right (by unfold loss; linarith) hB.le
      linarith
  intro hv
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := extrema hm.1 hf hq hv
  obtain ⟨hl,hr,hac,hfront,hback⟩ := outer hm.1 hn.1 hf ho hq ha hb
  refine ⟨a,b,ha,hb,hr,?_,?_⟩
  · have ht := cut_path hq hl.1 (hf.on hl)
    have hside := (hi.lower hm hq hj hf hl hl ht.1 ht.2.1).2
    have hmprice := split_at hq hf hl j v
    refine reconstruct (v := v) hn hfront hi.right_new (ht.2.2.2.1.trans hj) ?_ ?_
    · rw [ht.2.2.1];exact (hpass.1 J _ _ hl).2
    · have hceil := hi.upper
      simp only [sides,centreCost,front,back,start,stop] at hside hceil hmprice ⊢
      unfold loss
      linarith
  · have ht := cut_path hq hr.1 (hf.on hr)
    have hside := (hi.lower hm hq hj hf hr hr ht.1 ht.2.1).1
    have hmprice := split_at hq hf hr j v
    refine reconstruct (v := v) hn hi.left_new hback hi.begin_eq ?_ ?_
    · erw [hi.end_eq];exact (hpass.1 J _ _ hr).1
    · have hceil := hi.upper
      simp only [sides,centreCost,front,back,start,stop] at hside hceil hmprice ⊢
      unfold loss
      linarith

end TetrominoDeposition.Sh.Upright.Refill.Box
