/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Cut, sum and
replace histories with bar payments at the actual marks. Adapted from Shells,
Diameter.SpliceCut, SpliceJoin, SpliceSum, SplicePanels, SpliceStay.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

lemma cost_eq (p : History) (v : ℝ) : p.bandCost v = v * p.duration - p.barPay := rfl

lemma pay_eq (p : History) : p.barPay = (p.barNum:ℝ) / 4 := rfl

section Cut

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma splice_join_reward (p q : History) : (p.join q).barPay = p.barPay + q.barPay := by
  simp [History.barPay, Sh.Upright.pay, Bar.historyReward,History.join]
  ring

lemma splice_reward_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    p.barPay = (p.restrict p.first a).barPay + (p.restrict a p.last).barPay := by
  rw [← splice_join_reward,h.2.1 p none hp a ha]

lemma splice_nested_reward (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    ((p.restrict a b).restrict c d).barPay = (p.restrict c d).barPay := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [History.barPay, Sh.Upright.pay, Bar.historyReward,he]

lemma splice_reward (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    p.barPay = (p.restrict p.first a).barPay + (p.restrict a b).barPay +
      (p.restrict b p.last).barPay := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := splice_reward_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change (p.restrict p.first b).barPay =
    ((p.restrict p.first b).restrict p.first a).barPay +
    ((p.restrict p.first b).restrict a b).barPay at he
  rw [splice_nested_reward p le_rfl hab,splice_nested_reward p hl le_rfl] at he
  rw [splice_reward_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma splice_cost (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) (speed : ℝ) :
    p.bandCost speed = (p.restrict p.first a).bandCost speed + (p.restrict a b).bandCost speed +
      (p.restrict b p.last).bandCost speed := by
  simp only [cost_eq, History.duration,splice_reward h hp ha hb hw]
  dsimp only [History.restrict]
  ring

end Cut

section Join

variable {X : AxisZ} {p q r : History} {u a b v : Layer}

lemma splice_join (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hpq : p.finish = q.start) (hqr : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      w.barPay = p.barPay + q.barPay + r.barPay := by
  obtain ⟨he,hf⟩ := splice_two h hp hq hpq
  obtain ⟨hw,hg⟩ := splice_two h he hr (hf.trans hqr)
  exact ⟨_,hw,rfl,hg,by rw [splice_join_reward,splice_join_reward]⟩

lemma splice_replace (h : Cutting X) (hp : p.Across X none u v)
    (hw : p.Within a b) (hq : q.Across X none a b)
    (hi : q.start = p.site a) (hj : q.finish = p.site b) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = p.finish ∧
      w.barPay = p.barPay - (p.restrict a b).barPay + q.barPay := by
  have ha : IsLayer none a := hq.2.1 ▸ hq.1.1
  have hb : IsLayer none b := hq.2.2 ▸ hq.1.2.1
  obtain ⟨hl,h₁,h₂,hr,h₃,h₄⟩ := splice_outer h hp ha hb hw
  obtain ⟨w,h₅,h₆,h₇,h₈⟩ := splice_join h hl hq hr (h₂.trans hi.symm) (hj.trans h₃.symm)
  refine ⟨w,h₅,h₆.trans h₁,h₇.trans h₄,?_⟩
  rw [h₈,splice_reward h hp.1 ha hb hw]
  ring

end Join

section Sum

variable {X : AxisZ} {p : History} {a b c : Layer}

lemma splice_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : (p.restrict a a).bandCost v = 0 := by
  have he := BarBand.splice_cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

lemma splice_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {m : ℕ}
    (hw : p.Within (f 0) (f m)) (v : ℝ) :
    (∑ j ∈ Finset.range m, (p.restrict (f j) (f (j+1))).bandCost v) =
      (p.restrict (f 0) (f m)).bandCost v := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero,splice_cost_zero h hp ⟨hl _,hw.1,hw.2.2⟩]
  | succ m ih =>
    have hm := hf (Nat.zero_le m)
    have hs := hf (Nat.le_succ m)
    rw [Finset.sum_range_succ,ih ⟨hw.1,hm,hs.trans hw.2.2⟩,
      BarBand.splice_cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]

end Sum

section Panels

variable {X : AxisZ} {p : History} {a t : ℝ} {m j : ℕ}

lemma splice_panels (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, (splicePanel p a t j).bandCost v) =
      (p.restrict (before a) (before (a+m*t))).bandCost v := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,?_⟩
  · have he := (splice_restrict h hp (.inl rfl) (.inl rfl) (splicePanel_within ht hw hj)).1
    have he' : spliceFace a t (j+1) = before (a+j*t+t) := by
      unfold spliceFace
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
    unfold panel
    rw [← he']
    exact he
  · exact splicePanel_end h hp ht hw (Nat.lt_of_succ_lt hj)
  · have hf : p.Within (spliceFace a t 0) (spliceFace a t m) := by
      rw [spliceFace_zero]
      exact hw
    have he := splice_cost_sum h hp (spliceFace_mono a ht) (fun j => .inl rfl) hf v
    rw [spliceFace_zero] at he
    exact he

end Panels

section Quiet

variable {X : AxisZ} {p : History} {s t : ℝ} {z : Cell.Tag}

lemma splice_quiet (hquiet : ∀ u, ¬ Launch X t u)
    (hp : p.Across X none (before t) (after t)) :
    p.finish = p.start ∧ p.barPay = 0 := by
  have he : p.steps = [] := by
    cases he : p.steps with
    | nil => rfl
    | cons d ds =>
      obtain ⟨_,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)
      obtain ⟨s,e,hs,rfl,he',_⟩ := splice_required.mp hr
      have hst := splice_instant_eq (hp.2.1.symm.trans_le hc)
        (he'.symm.trans_le (hb.trans_eq hp.2.2))
      exact (hquiet _ (hst ▸ hs)).elim
  simp [History.finish,History.site,History.word,History.barPay,
    Sh.Upright.pay,Bar.historyReward,he,Cell.tracedSites]

end Quiet

end TetrominoDeposition.Shells.Interior.BarIn
