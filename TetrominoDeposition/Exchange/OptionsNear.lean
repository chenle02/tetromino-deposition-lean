/-
Le Chen. Contenders of the whole slab are close to the witnesses, so an option path of
small slack is near the cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsCut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {hor : Time} {l : Ordered.Offers} {p q : History}
  {β w : ℝ}

/-- Paths of slack at most β from this list stay within w of each other. -/
def Tight (n : Counts) (b : Cell.Bits) (hor : Time) (β w : ℝ) (l : Ordered.Offers) : Prop :=
  ∃ Y, Shifted n b hor Y ∧ ¬ Diameter.Wide 0 hor β w (.free l.site) l.offer Y

lemma tight_close (hn : good n) (h : Tight n b hor β w l)
    (hp : Whole n b hor p) {k : Fin l.size} (hk : l.site k = p.start)
    (hs : mAVal n b hor l - (l.offer k + p.reward) ≤ β)
    (hq : Whole n b hor q) {j : Fin l.size} (hj : l.site j = q.start)
    (ht : mAVal n b hor l - (l.offer j + q.reward) ≤ β) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ hor) :
    |(p.site (before (-t)) : ℝ) - q.site (before (-t))| ≤ w := by
  obtain ⟨Y,hY,hW⟩ := h
  by_contra hc
  rw [not_le] at hc
  have hon : ∀ {p}, Whole n b hor p → (toSlab hor p).On none (moveLayer hor (before (-t))) := by
    intro p hp
    have h2 := toSlab_mem hY hp
    refine ⟨.inl rfl,?_,?_⟩
    · rw [h2.2.1,moveLayer_before]
      exact before_le (by linarith)
    · rw [h2.2.2,moveLayer_before]
      have h3 : before (-t+(hor:ℝ)) ≤ before (0+(hor:ℝ)) := before_le (by linarith)
      exact h3.trans (Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,Fin.zero_le _⟩))
  refine hW ⟨moveLayer hor (before (-t)),toSlab hor p,toSlab hor q,
    contender_slab hn hY hp hk hs,contender_slab hn hY hq hj ht,hon hp,hon hq,?_⟩
  rwa [toSlab_site,toSlab_site]

/-- The maximum of a list with a path is its real value. -/
lemma le_best (hn : good n) (hp : Whole n b hor p) {k : Fin l.size} (hk : l.site k = p.start) :
    l.offer k + p.reward ≤ mAVal n b hor l := by
  have h := le_mABot (l := l) hn hp hk
  have hb : mABot n b hor l ≠ ⊥ := fun e => by
    rw [e] at h
    exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [mAVal,← hv]
  rw [← hv] at h
  exact WithBot.coe_le_coe.mp h

namespace System

variable {s : System} {C R L : ℝ} {o : ZeroOption} {J : Bool} {c : ℝ}

/-- One list, the class A or the singleton. -/
lemma near_one (hA : s.Admissible) (hR : GradientsAt s.counts s.bits s.hor C R)
    (hC : reachVal s.counts s.bits s.hor.toNNReal s.hor.toNNReal s.list ≤ C*s.hor+5)
    (hp : p.Across s.axis o (before (-s.cut.1)) (before s.rest))
    (hs : p.start+s.cut.2 = s.list.j ∨ ∃ k, s.list.site k = p.start+s.cut.2)
    {k : Fin l.size} (hk : l.site k = p.start+s.cut.2)
    (hT : Tight s.counts s.bits s.hor.toNNReal β w l) (hβ : 5*L+1+R ≤ β)
    (hq : Whole s.counts s.bits s.hor.toNNReal q) {j : Fin l.size} (hj : l.site j = q.start)
    (hsq : mAVal s.counts s.bits s.hor.toNNReal l - (l.offer j + q.reward) ≤ β) :
    l.offer k + p.reward ≤ mAVal s.counts s.bits s.hor.toNNReal l + 1 + R ∧
    (mAVal s.counts s.bits s.hor.toNNReal l - 5*L ≤ l.offer k + p.reward →
      |((p.site (before 0)+s.cut.2:ℤ):ℝ) - q.site (before (-s.rest))| ≤ w) := by
  have hx : |((p.site (before 0)+s.cut.2:ℤ):ℝ)| ≤ C*s.hor+5 := by
    obtain ⟨q1,h1,-⟩ := arrive hA hp
    obtain ⟨q2,h2,h3⟩ := continues hA.good s.bits (bot_le : (0:Time) ≤ s.rest.toNNReal)
      (p.site (before 0)+s.cut.2)
    obtain ⟨h4,-,h5⟩ := join_at h1 ⟨h2,h3,rfl⟩
    have h6 := site_reach (l := s.list) hA.good (whole_iff.mpr h4.1) (by rwa [h4.2.1])
      (rest_lt hA)
    rw [h5] at h6
    exact h6.trans hC
  obtain ⟨u,h1,h2,h3,h4⟩ := compare hA hp hR hx
  have hk' : l.site k = u.start := hk.trans h2.symm
  have h5 := le_best hA.good h1 hk'
  refine ⟨by linarith,fun h6 => ?_⟩
  have h7 := tight_close hA.good hT h1 hk' (by linarith) hq hj hsq (rest_pos hA).le
    (by rw [hor_coe hA,rest]; linarith [hA.time.1])
  rw [rest_coe hA] at h3
  rwa [h3] at h7

/-- Part 2 at the cut. -/
theorem near_cut (hA : s.Admissible) (hR : GradientsAt s.counts s.bits s.hor C R)
    (hC : reachVal s.counts s.bits s.hor.toNNReal s.hor.toNNReal s.list ≤ C*s.hor+5)
    {e : ℝ} (hP : PathsAt s.counts s.bits s.hor s.list s.cut e) (he : e ≤ β)
    (h1 : Tight s.counts s.bits s.hor.toNNReal β w s.list)
    (h2 : Tight s.counts s.bits s.hor.toNNReal β w (single s.list)) (hβ : 5*L+1+R ≤ β) :
    s.NearCut L (1+R) (w+3) := by
  obtain ⟨-,-,-,k0,p0,q0,hp0,hq0,hk0,hj0,z1,z2,-,-,-,-,-,s1,s2⟩ := hP
  have hw : ∀ {p : History}, p.Across (0,Cell.storeField (Cell.fieldOf s.counts s.bits)) none
      (before (-s.hor)) (before 0) → Whole s.counts s.bits s.hor.toNNReal p := by
    intro p h
    rw [Whole,hor_coe hA]
    exact h
  intro o _ J p c hr
  -- the bound at the cut layer gives the bound on every layer there
  have hfin : |(p.site (before 0):ℝ)| ≤ w+1 → ∀ a, p.On o a → time a = 0 →
      |(p.site a:ℝ)| ≤ w+3 := by
    intro h a ha h0
    have ha' : before 0 ≤ a ∧ a ≤ after 0 := by
      rcases ha.1 with h | h | ⟨-,h⟩
      · rw [h,h0]; exact ⟨le_rfl,(before_between.trans between_after).le⟩
      · rw [h,h0]; exact ⟨(before_between.trans between_after).le,le_rfl⟩
      · rw [h]; exact ⟨before_between.le,between_after.le⟩
    have h3 := zero_sites hA hr.1 ha'.1 ha'.2
    have h4 : |(p.site a:ℝ) - p.site (before 0)| ≤ 2 := by exact_mod_cast h3
    have := abs_sub_abs_le_abs_sub (p.site a:ℝ) (p.site (before 0))
    linarith
  cases J with
  | true =>
    obtain ⟨hp,k,hk,rfl⟩ := hr
    obtain ⟨h3,h4⟩ := near_one hA hR hC hp (.inr ⟨k,hk⟩) hk h1 hβ (hw hp0) hk0 (s1.trans he)
    refine ⟨by change _ ≤ mAVal _ _ _ _ + _; linarith,fun h5 => hfin ?_⟩
    have h6 := h4 h5
    have z1' : p0.site (before (-s.rest)) = s.cut.2 := z1
    rw [z1'] at h6
    push_cast at h6
    rw [add_sub_cancel_right] at h6
    linarith
  | false =>
    obtain ⟨hp,hk,rfl⟩ := hr
    have s2' : mAVal s.counts s.bits s.hor.toNNReal (single s.list) -
        ((single s.list).offer (0 : Fin 1) + q0.reward) ≤ β := by
      rw [single_mAVal]
      change _ - ((0:ℝ) + _) ≤ β
      rw [zero_add]
      exact s2.trans he
    obtain ⟨h3,h4⟩ := near_one (k := (0 : Fin 1)) hA hR hC hp (.inl hk) hk.symm h2 hβ (hw hq0)
      (j := (0 : Fin 1))
      hj0.symm s2'
    rw [single_mAVal] at h3 h4
    refine ⟨by change _ ≤ mJVal _ _ _ _ + _; change (0:ℝ) + _ ≤ _ at h3; linarith,
      fun h5 => hfin ?_⟩
    have h6 := h4 h5
    have z2' : q0.site (before (-s.rest)) = s.cut.2+1 := z2
    rw [z2'] at h6
    push_cast at h6
    have h7 := abs_sub_abs_le_abs_sub (p.site (before 0):ℝ) 1
    rw [abs_one] at h7
    have e1 : (p.site (before 0):ℝ) + s.cut.2 - (s.cut.2+1) = p.site (before 0) - 1 := by ring
    rw [e1] at h6
    linarith

end System

end TetrominoDeposition.Exchange
