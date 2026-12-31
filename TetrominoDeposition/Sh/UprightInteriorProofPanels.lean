/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Panel endpoints,
quiet deterministic faces and the total loss to panel optimizers. Adapted from Shells,
Interior.TwinCuts, Interior.TwinBest, Interior.TwinLead, Interior.TwinJoin.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSplice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section TwinCuts

variable {a t v : ℝ} {X : AxisZ} {p : History} {m : ℕ}

lemma twin_trim (h : Cutting X) (ht : 0 < t) (hq : ∀ z, ¬ Launch X (a+t) z)
    (hp : slab a t X p) :
    let q := p.restrict (before a) (before (a+t))
    panel a t X q ∧ q.start = p.start ∧ q.finish = p.finish ∧ q.barPay = p.barPay ∧
      q.bandCost v = p.bandCost v := by
  have hl : before a ≤ before (a+t) :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ ht))
  have hr := (Diameter.splice_before_lt_after (a+t)).le
  have hw : p.On none (before (a+t)) :=
    ⟨.inl rfl,hp.2.1.trans_le hl,hr.trans_eq hp.2.2.symm⟩
  obtain ⟨h₁,hs,hf⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,hl,hw.2.2⟩
  obtain ⟨h₂,hs',hf'⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inr (.inl rfl))
    ⟨hw.2.1,hr,hp.2.2.ge⟩
  obtain ⟨he,hz⟩ := splice_quiet hq h₂
  have hu := splice_reward_cut h hp.1 hw
  rw [hp.2.1,hp.2.2,hz,add_zero] at hu
  have hh := Diameter.splice_start h hp.1
  rw [hp.2.1] at hh
  refine ⟨h₁,hs.trans hh.symm,?_,hu.symm,?_⟩
  · rw [hf,History.finish,hp.2.2]
    exact hs'.symm.trans (he.symm.trans hf')
  · rw [cost_eq,cost_eq,← hu,History.duration,History.duration,hp.2.1,hp.2.2]
    rfl

lemma twin_panel_sum (h : Cutting X) (ht : 0 < t)
    (hp : panel a (m*t) X p) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, (splicePanel p a t j).bandCost v) = p.bandCost v := by
  have hw : p.Within (before a) (before (a+m*t)) := by
    rw [← hp.2.1,← hp.2.2]
    exact ⟨le_rfl,hp.1.2.2.1,le_rfl⟩
  obtain ⟨ha,hb,he⟩ := splice_panels h hp.1 ht.le hw v
  refine ⟨ha,hb,he.trans ?_⟩
  have hu := hp.1.2.2.1
  have h₁ : p.On none p.first := ⟨hp.1.1,le_rfl,hu⟩
  have h₂ : p.On none p.last := ⟨hp.1.2.1,hu,le_rfl⟩
  have hs := splice_cost h hp.1 h₁.1 h₂.1 ⟨le_rfl,hu,le_rfl⟩ v
  rw [splice_cost_zero h hp.1 h₁,splice_cost_zero h hp.1 h₂,zero_add,add_zero] at hs
  rw [← hp.2.1,← hp.2.2]
  exact hs.symm

end TwinCuts

section TwinBest

variable {a t v : ℝ} {X : AxisZ} {p q : History}

def TwinBest (a t : ℝ) (X : AxisZ) (p q : History) : Prop :=
  panel a t X q ∧ sameEnds p q ∧
    ∀ r, panel a t X r → sameEnds p r → r.barPay ≤ q.barPay

lemma twin_best (hs : FiniteSearch X) (hp : panel a t X p) :
    ∃ q, TwinBest a t X p q := by
  let U := {q | panel a t X q ∧ sameEnds p q}
  have hf : U.Finite := (hs none (before a) (before (a+t)) p.start).subset
    fun q hq => ⟨hq.1,hq.2.1⟩
  obtain ⟨q,hu,hm⟩ := hf.toFinset.exists_max_image History.barPay
    ⟨p,hf.mem_toFinset.mpr ⟨hp,rfl,rfl⟩⟩
  simp only [Set.Finite.mem_toFinset] at hu hm
  exact ⟨q,hu.1,hu.2,fun r h h' => hm r ⟨h,h'⟩⟩

end TwinBest

section TwinLead

variable {a t v w y b : ℝ} {X : AxisZ} {p q : History}

lemma twin_loss (hp : panel a t X p) (hq : panel a t X q) (v : ℝ) :
    p.bandCost v - q.bandCost v = (q.barPay:ℝ) - p.barPay := by
  rw [cost_eq,cost_eq,History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  ring

lemma TwinBest.nonneg (h : TwinBest a t X p q) (hp : panel a t X p) (v : ℝ) :
    0 ≤ p.bandCost v - q.bandCost v := by
  rw [twin_loss hp h.1]
  exact sub_nonneg.mpr (h.2.2 p hp ⟨rfl,rfl⟩)

lemma TwinBest.mid (h : TwinBest a t X p q) (hp : panel a t X p)
    (hc : Cutting X) (ht : 0 < t) (hz : ∀ z, ¬ Launch X (a+t) z)
    (hs : p.start ∈ siteWindow y w) (he : p.finish ∈ siteWindow y w)
    (hb : p.bandCost v - q.bandCost v ≤ b) :
    p.site (middle a t) ∈ Mid a t y w b X := by
  obtain ⟨hp',hf⟩ := shut_panel hz hp
  obtain ⟨hq',hg⟩ := shut_panel hz h.1
  let f := Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)
  have hmax : Maximum (slab a t X) f ↑(q.barPay : ℝ) := by
    refine maximum_iff.mpr ⟨⟨_,hq',0,⟨0,?_,rfl⟩,(zero_add _).symm⟩,?_⟩
    · exact Prod.ext h.2.1.1.symm (hg.trans h.2.1.2).symm
    · rintro r u ⟨hr,z,⟨j,hj,hz'⟩,hu⟩
      obtain ⟨hr',hs',he',hw,_⟩ := twin_trim (v := v) hc ht hz hr
      have h₁ : p.start = r.start := congrArg Prod.fst hj
      have h₂ : p.finish = r.finish := congrArg Prod.snd hj
      have hu' := h.2.2 _ hr' ⟨hs'.trans h₁.symm,he'.trans h₂.symm⟩
      rw [hw] at hu'
      have hz'' : z = 0 := hz'.symm
      rw [hu,hz'',zero_add]
      exact hu'
  refine ⟨shut p (a+t),⟨hs,?_,?_⟩,rfl⟩
  · rwa [hf]
  · change Contender _ (Pairs (m := 1)
      (fun _ => (p.start,(shut p (a+t)).finish)) (fun _ => 0)) _ _
    rw [hf]
    rw [twin_loss hp h.1] at hb
    exact (contender_at hmax).mpr ⟨p.barPay,
      ⟨hp',0,⟨0,Prod.ext rfl hf.symm,rfl⟩,(zero_add _).symm⟩,hb⟩

end TwinLead

section TwinJoin

variable {a t v : ℝ} {m : ℕ} {X : AxisZ} {q : ℕ → History}

lemma twin_join (hc : Cutting X) (hm : 0 < m)
    (hq : ∀ j < m, panel (a+j*t) t X (q j))
    (hh : ∀ j, j+1 < m → (q j).finish = (q (j+1)).start) (v : ℝ) :
    ∃ r, panel a (m*t) X r ∧ r.start = (q 0).start ∧ r.finish = (q (m-1)).finish ∧
      r.bandCost v = ∑ j ∈ Finset.range m, (q j).bandCost v := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨q 0,?_,rfl,rfl,by simp⟩
      simpa using hq 0 hm
    obtain ⟨r,hr,hs,hf,hv⟩ := ih (Nat.pos_of_ne_zero hn)
      (fun j hj => hq j (Nat.lt_succ_of_lt hj)) (fun j hj => hh j (Nat.lt_succ_of_lt hj))
    have h₁ := hq n (Nat.lt_succ_self n)
    have h₂ : r.finish = (q n).start := by
      rw [hf,hh (n-1) (by omega),Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    obtain ⟨hw,hw'⟩ := splice_two hc hr h₁ h₂
    have he : a + (↑(n+1:ℕ):ℝ)*t = a+n*t+t := by rw [Nat.cast_succ]; ring
    refine ⟨r.join (q n),?_,hs,hw',?_⟩
    · rw [panel,he]
      exact hw
    · rw [BarBand.join_cost (hr.2.2.trans h₁.2.1.symm),Finset.sum_range_succ,hv]

def PanelFloor (X : AxisZ) (a T v W L : ℝ) : Prop :=
  ∀ p, panel a T X p → p.start ∈ siteWindow 0 W → -L ≤ p.bandCost v

lemma twin_losses {W L U : ℝ} {p : History} (hc : Cutting X) (hs : FiniteSearch X)
    (ht : 0 < t) (hm : 0 < m) (hf : PanelFloor X a (m*t) v W L)
    (hp : panel a (m*t) X p) (hw : p.start ∈ siteWindow 0 W) (hu : p.bandCost v ≤ U) :
    ∃ q : ℕ → History,
      (∀ j < m, TwinBest (a+j*t) t X (splicePanel p a t j) (q j)) ∧
      (∑ j ∈ Finset.range m, ((splicePanel p a t j).bandCost v - (q j).bandCost v)) ≤ U+L := by
  have : Nonempty History := ⟨p⟩
  obtain ⟨h₁,h₂,h₃⟩ := twin_panel_sum hc ht hp v
  choose! q hq using fun j hj => twin_best hs (h₁ j hj)
  have hj (j : ℕ) (hj : j+1 < m) : (q j).finish = (q (j+1)).start :=
    (hq j (by omega)).2.1.2.trans ((h₂ j hj).trans (hq _ hj).2.1.1.symm)
  obtain ⟨r,hr,hstart,_,hcost⟩ := twin_join hc hm (fun j h => (hq j h).1) hj v
  have hzero := hstart.trans ((hq 0 hm).2.1.1.trans (twin_panel_zero hc hp))
  have hlow := hf _ hr (hzero.symm ▸ hw)
  refine ⟨q,hq,?_⟩
  rw [Finset.sum_sub_distrib,h₃,← hcost]
  linarith only [hlow,hu]

end TwinJoin

end TetrominoDeposition.Shells.Interior.BarIn
