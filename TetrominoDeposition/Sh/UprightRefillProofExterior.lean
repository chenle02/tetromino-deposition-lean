/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Exterior (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofVisits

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

variable {Q : Box} {m n f : Counts} {p : History} {a b c : Layer}

def Outside (Q : Box) (m n : Counts) : Prop :=
  ∀ t x, ¬ Q.inside 0 ((Q.d.H:ℝ)-(t:Time)) x → (ring m x t ↔ ring n x t)

lemma Outside.symm (h : Q.Outside m n) : Q.Outside n m :=
  fun t x ht => (h t x ht).symm

lemma Filled.outside (h : Q.Filled m f n) : Q.Outside m n := by
  intro t x ht
  rw [h.2,ite_eq_right ht]

lemma spans (T : Time) : Span (pre T) (pre 0) :=
  span_pre bot_le

lemma Framed.between (h : Q.Framed) {x : ℤ} {e : ℝ} (hc : Q.point e c x) :
    Q.left < c ∧ c < Q.right := by
  have hi := strip.mp hc.2.1
  exact ⟨h.before_lo.trans_le (low hc.1 hi.1),(high hc.1 hi.2).trans_lt h.after_hi⟩

lemma Framed.on (h : Q.Framed) {x : ℤ} {e : ℝ} (hc : Q.point e c x) :
    c ∈ Icc (pre Q.d.H) (pre 0) :=
  ⟨h.start.trans (h.between hc).1.le,(h.between hc).2.le.trans h.stop⟩

lemma age_pre (d : Data) (t : Time) : age d (pre t) = (d.H:ℝ) - t := by
  change -(t:ℝ) + d.H = _
  ring

lemma outside_path (hm : regular m) (hn : regular n) (ha : Q.Outside m n)
    (hp : path m (pre Q.d.H) (pre 0) p) (ho : Q.visits p = ∅) :
    path n (pre Q.d.H) (pre 0) p := by
  refine transfer hm hn (spans _) hp fun t ht hu => ha t _ fun h => ?_
  have hl := (span_instant t).1
  have he : pre t ∈ Q.visits p := ⟨on_path hp hl ⟨ht,(pre_le_post _).trans hu⟩,hl,
    by rw [age_pre]; exact h⟩
  exact Set.notMem_empty _ (ho ▸ he)

lemma changed_piece (hm : regular m) (hn : regular n) (ha : Q.Outside m n)
    (hp : path m (pre Q.d.H) (pre 0) p) (hl : IsLayer none a) (hr : IsLayer none b)
    (hi : pre Q.d.H ≤ a) (hk : b ≤ pre 0) (hab : a ≤ b)
    (hmiss : ∀ t, pre t ∈ Q.visits p → pre t < a ∨ b ≤ pre t) :
    path n a b (p.restrict a b) := by
  have hp' := restrict_across hp.1 hl hr
    ⟨hp.2.1.trans_le hi,hab,hk.trans_eq hp.2.2.symm⟩
  refine transfer hm hn ⟨hl,hr,hab,hk.trans (pre_le_post _)⟩ hp' ?_
  intro t ht hu
  have htb := lt_of_lt_of_le (show pre t < post t from pre_lt_post _) hu
  rw [site_piece hp.1.2.2.2.1 ⟨ht,htb.le⟩]
  refine ha t _ fun h => ?_
  have ht' := (span_instant t).1
  have he : pre t ∈ Q.visits p := ⟨on_path hp ht' ⟨hi.trans ht,htb.le.trans hk⟩,
    ht',by rw [age_pre];exact h⟩
  exact (hmiss t he).elim ht.not_gt htb.not_ge

lemma enlarged (hm : regular m) (hf : Q.Framed) (hp : path m (pre Q.d.H) (pre 0) p)
    (hb : b ∈ Q.visits p) : Q.point 1 (after (time b)) (p.site (after (time b))) := by
  refine ⟨post_layer _ _,hb.2.2.1,?_⟩
  have hstep : |(p.site (after (time b)) : ℝ) - p.site b| ≤ 1 := by
    rcases hb.1.1 with h|h|⟨h,_⟩
    · have hu : time b ≤ 0 := by
        have hu := time_le (hf.on hb.2).2
        simpa [pre,time,Shells.before] using hu
      let t := (-time b).toNNReal
      have ht : -(t:ℝ) = time b := by simp [t,Real.coe_toNNReal _ (neg_nonneg.mpr hu)]
      have he : b = pre t := by unfold pre;rw [ht];exact h
      have he' : after (time b) = post t := by unfold post;rw [ht]
      have hi := (hf.on hb.2).1.trans_eq he
      have hc := span_instant t
      have hbound : post t ≤ pre 0 := by
        have hz := (strip.mp hb.2.2.1).2
        have hle : time (post t) ≤ Q.hi := ht.le.trans hz
        exact ((high hc.2.1 hle).trans hf.after_hi.le).trans hf.stop
      have hx := restrict_across hp.1 hc.1 hc.2.1
        ⟨hp.2.1.trans_le hi,hc.2.2.1,hbound.trans_eq hp.2.2.symm⟩
      have hd := instant_only hm hx
      have hle : |(p.restrict (pre t) (post t)).finish - (p.restrict (pre t) (post t)).start| ≤ 1 := by
        split at hd
        · exact hd.1
        · simp [hd.1]
      change |(p.restrict (pre t) (post t)).site (post t) - p.site (pre t)| ≤ 1 at hle
      rw [site_piece hp.1.2.2.2.1 ⟨hc.2.2.1,le_rfl⟩] at hle
      rw [he',he]
      exact_mod_cast hle
    · rw [← h]; simp
    · exact (h rfl).elim
  have hh := hb.2.2.2
  linarith [abs_sub_le (p.site (after (time b)):ℝ) (p.site b) (Q.b.2:ℝ)]

lemma outer (hm : regular m) (hn : regular n) (hf : Q.Framed) (ha : Q.Outside m n)
    (hp : path m (pre Q.d.H) (pre 0) p)
    (h₁ : IsLeast (Q.visits p) a) (h₂ : IsGreatest (Q.visits p) b) :
    let c := after (time b)
    Q.point 1 a (p.site a) ∧ Q.point 1 c (p.site c) ∧ a ≤ c ∧
    path n (pre Q.d.H) a (p.restrict (pre Q.d.H) a) ∧
    path n c (pre 0) (p.restrict c (pre 0)) := by
  let c := after (time b)
  have hb := h₂.1.1.1
  have he := enlarged hm hf hp h₂.1
  have h := (faces hb).2
  have h₃ := h₁.1.2
  refine ⟨⟨h₃.1,h₃.2.1,by linarith [h₃.2.2]⟩,he,(h₁.2 h₂.1).trans h,
    changed_piece hm hn ha hp (pre_layer _ _) h₃.1 le_rfl (hf.on h₃).2
      (hf.on h₃).1 (fun _ hx => .inr (h₁.2 hx)),
    changed_piece hm hn ha hp he.1 (pre_layer _ _) (hf.on he).1 le_rfl (hf.on he).2 ?_⟩
  intro t hx
  have hxc : pre t ≤ after (time b) := (h₂.2 hx).trans h
  refine .inl (lt_of_le_of_ne hxc ?_)
  intro k
  have heq : (0 : Fin 3) = 2 := congrArg (fun z => (ofLex z).2) k
  contradiction

end TetrominoDeposition.Sh.Upright.Refill.Box
