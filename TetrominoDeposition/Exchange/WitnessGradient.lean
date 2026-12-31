/-
Le Chen. The difference of the free continuation at two near sites, at one time: the
reward over a short window, the range of the winner there and a connection. Book, Chapter 16.
The connection bound of the cell chapter replaces the walk by E moves.
-/
module

public import TetrominoDeposition.Exchange.WitnessSteps
public import TetrominoDeposition.Exchange.CutsEarly
public import TetrominoDeposition.Cell.ConnectionBound
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable Early Sizes
open Shells.Variables (Scales)
open Graphical (Counts good Time Route chain chain_mono)

variable {n : Counts} {b : Cell.Bits} {a c r s : Time} {x y z : ℤ} {k : ℕ}

lemma passage_le_cont (hn : good n) {q : ℤ}
    (h : (q:WithBot ℤ) ≤ Cell.passage n (Cell.marks b) 0 r x y) : (q:ℝ) ≤ cont n b r y := by
  cases hp : Cell.passage n (Cell.marks b) 0 r x y with
  | bot => rw [hp] at h; exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot
  | coe v =>
    rw [hp] at h
    obtain ⟨⟨cs,h1⟩,-⟩ := passage_greatest hn bot_le hp
    exact (Int.cast_le.mpr (WithBot.coe_le_coe.mp h)).trans (le_cont hn h1)

/-- A connection of nonnegative reward carries the continuation. -/
lemma cont_connect (hn : good n) (h : s ≤ r)
    (h0 : 0 ≤ Cell.passage n (Cell.marks b) s r x y) : cont n b s x ≤ cont n b r y := by
  obtain ⟨cs,z,q,h1,e⟩ := cont_route hn b s x
  rw [e]
  have h2 : (q:WithBot ℤ) ≤ Cell.passage n (Cell.marks b) 0 s z x :=
    Cell.best_weight hn bot_le ⟨cs,h1⟩
  refine passage_le_cont (x := z) hn ?_
  calc (q:WithBot ℤ) = q + 0 := (add_zero _).symm
    _ ≤ _ := add_le_add h2 h0
    _ ≤ _ := Cell.join_bound hn bot_le h

lemma cont_mono (hn : good n) (h : s ≤ r) : cont n b s y ≤ cont n b r y :=
  cont_connect hn h (Cell.passage_stay hn h)

/-- A route is no longer than the chains of its window. -/
lemma short_route (hk : ¬chain n a (k+1) y (Ioc a c)) {cs : List ℤ} {q : ℤ}
    (h : Route n (Cell.marks b) a y (Ioc a c) cs x q) : (q:ℝ) ≤ k := by
  have h1 := route_reward h
  have h2 : cs.length ≤ k := by
    by_contra hc
    exact hk (chain_short (route_chain h).1 (Nat.succ_le_of_lt (not_le.mp hc)))
  exact_mod_cast h1.trans (Int.ofNat_le.mpr h2)

lemma cont_short (hn : good n) (hk : ¬chain n 0 (k+1) y (Ioc 0 c)) : cont n b c y ≤ k := by
  obtain ⟨cs,z,q,h1,e⟩ := cont_route hn b c y
  rw [e]
  exact short_route hk h1

/-- The best paths from y over the clock window (0,c]. -/
def Exit (n : Counts) (b : Cell.Bits) (c : Time) (y : ℤ) (p : History) : Prop :=
  ∃ x, Endpoints (pastAxis n b) none (before (-(c:ℝ))) (before (-((0:Time):ℝ))) y x p ∧
    cont n b c y = p.reward

lemma exit_exists (hn : good n) (b : Cell.Bits) (c : Time) (y : ℤ) : ∃ p, Exit n b c y p := by
  obtain ⟨p,x,h1,h2⟩ := exit_attained hn b c y
  exact ⟨p,x,h1,WithBot.coe_injective ((cont_coe hn y).symm.trans h2)⟩

/-- The reward up to an earlier time is short, the rest is a continuation. -/
lemma exit_split (hn : good n) (h : a ≤ c) (hk : ¬chain n a (k+1) y (Ioc a c)) {p : History}
    (hp : Exit n b c y p) : cont n b c y ≤ k + cont n b a (p.site (before (-(a:ℝ)))) := by
  obtain ⟨x,⟨h1,rfl,rfl⟩,e⟩ := hp
  have o1 : before (-(c:ℝ)) ≤ before (-(a:ℝ)) := layer_mono (neg_le_neg (NNReal.coe_le_coe.mpr h))
  have o2 : before (-(a:ℝ)) ≤ before (-((0:Time):ℝ)) :=
    layer_mono (by rw [NNReal.coe_zero]; linarith [a.coe_nonneg])
  obtain ⟨p1,p2,r1⟩ := split_at h1 (.inl rfl) o1 o2
  have q1 := reward_le_pval hn h p1
  have q2 := (reward_le_pval (s := 0) hn bot_le p2).trans (pval_le_sMax hn _ _)
  have q3 : (((p.restrict (before (-(a:ℝ))) (before (-((0:Time):ℝ)))).reward:ℝ):WithBot ℝ) ≤
      ((cont n b a (p.site (before (-(a:ℝ)))):ℝ):WithBot ℝ) := by
    rw [← cont_coe hn]; exact q2
  have q4 := WithBot.coe_le_coe.mp q3
  have q5 : ((p.restrict (before (-(c:ℝ))) (before (-(a:ℝ)))).reward:ℝ) ≤ k := by
    unfold pval at q1
    cases hq : Cell.passage n (Cell.marks b) a c (p.site (before (-(a:ℝ)))) p.start with
    | bot => rw [hq] at q1; exact absurd (le_bot_iff.mp q1) WithBot.coe_ne_bot
    | coe v =>
      rw [hq] at q1
      obtain ⟨⟨cs,h3⟩,-⟩ := passage_greatest hn h hq
      exact (WithBot.coe_le_coe.mp q1).trans (short_route hk h3)
  rw [e,r1,Int.cast_add]
  linarith

/-- The comparison at one cut time r of the clocks, from three events. -/
lemma gradient_one (hn : good n) {m : ℕ} {ρ : ℝ} (h1 : a+m ≤ r) (h2 : r ≤ c)
    (hk : ¬chain n a (k+1) y (Ioc a c))
    (hR : ∀ p, Exit n b c y p → |(y:ℝ) - p.site (before (-(a:ℝ)))| ≤ ρ)
    (hP : ∀ z : ℤ, |(y:ℝ)-z| ≤ ρ → 0 ≤ Cell.passage n (Cell.marks b) a (a+m) z x) :
    cont n b r y ≤ cont n b r x + k := by
  obtain ⟨p,hp⟩ := exit_exists hn b c y
  have ha : a ≤ a+m := le_self_add
  have h3 := exit_split hn (ha.trans (h1.trans h2)) hk hp
  have h4 := cont_connect hn ha (hP _ (hR p hp))
  linarith [cont_mono (b := b) (y := y) hn h2,cont_mono (b := b) (y := x) hn h1]

/-! ### The three events -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma chain_prob (h : Graphical.Clocks P N) (hac : a ≤ c) (hk : 200*((c:ℝ)-a) ≤ k) (h1 : 1 ≤ k) :
    P {ω | chain (N ω) a k y (Ioc a c)} ≤ ENNReal.ofReal (Real.exp (-k)) := by
  have hd := ((Graphical.depth_and_good h).1 a c hac y k h1).2
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hd.trans
    (factor_small (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hac)) hk))

lemma miss_prob {d : ℝ} (hd : ∀ (a : Time) (m : ℕ) (x y : ℤ),
      P.real {ω | Cell.passage (N ω) (Cell.marks (B ω)) a (a+m) x y < 0} ≤
        Real.exp (|((x-y : ℤ) : ℝ)| - d*m)) {m : ℕ} {u : ℝ}
    (hu : |((x-y : ℤ) : ℝ)| + u ≤ d*m) :
    P {ω | ¬ 0 ≤ Cell.passage (N ω) (Cell.marks (B ω)) a (a+m) x y} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  simp only [not_le]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((hd a m x y).trans (Real.exp_le_exp.mpr (by linarith)))

/-- One site as a list. -/
def point (y : ℤ) : Ordered.Offers := ⟨1,one_pos,fun _ => y,fun _ => 0,y⟩

/-- The range of the best paths, from the ordinary intervals at one list. -/
lemma far_prob {S : Scales} {v w L q : ℝ} {G : Set Ω} (hG : ∀ ω ∈ G, good (N ω))
    (hB : 0 ≤ S.B w) (hw : 0 ≤ w) (hwc : w ≤ c) (ha : (a:ℝ) = c-w)
    (h : (P.prod P).real {z | ∃ p : History,
      Contender (Diameter.slab (-(c:ℝ)) c (Prod.map (Cell.stored N B) (Cell.stored N B) z))
        (Free (point y).site (point y).offer) (S.B w) p ∧ ¬Diameter.RangeCost S v w L p} ≤ q) :
    P {ω | ω ∈ G ∧ ∃ p, Exit (N ω) (B ω) c y p ∧
      L*S.W w < |(y:ℝ) - p.site (before (-(a:ℝ)))|} ≤ ENNReal.ofReal q := by
  have hsub : (univ : Set Ω) ×ˢ {ω | ω ∈ G ∧ ∃ p, Exit (N ω) (B ω) c y p ∧
      L*S.W w < |(y:ℝ) - p.site (before (-(a:ℝ)))|} ⊆ {z | ∃ p : History,
      Contender (Diameter.slab (-(c:ℝ)) c (Prod.map (Cell.stored N B) (Cell.stored N B) z))
        (Free (point y).site (point y).offer) (S.B w) p ∧ ¬Diameter.RangeCost S v w L p} := by
    rintro ⟨ω',ω⟩ ⟨-,hω,p,⟨x,⟨h1,rfl,h3⟩,e⟩,hp⟩
    have hn := hG ω hω
    have hW : Whole (N ω) (B ω) c p := whole_iff.mpr h1
    have hm : mAVal (N ω) (B ω) c (point p.start) = cont (N ω) (B ω) c p.start := by
      have h4 : mABot (N ω) (B ω) c (point p.start) = sMax (N ω) (B ω) c p.start :=
        single_mABot (l := point p.start)
      rw [mAVal,h4]; rfl
    refine ⟨endAt (after 0) p,contender_past (u := Cell.stored N B ω') (l := point p.start)
      (k := (0 : Fin 1)) hn hW rfl ?_,fun hr => ?_⟩
    · rw [hm,e]
      change (p.reward:ℝ) - (0 + (p.reward:ℝ)) ≤ _
      linarith
    · have h5 := range_top hW hwc hr hw le_rfl
      rw [← ha] at h5
      exact absurd hp (not_lt.mpr h5)
  calc _ = (P.prod P) ((univ : Set Ω) ×ˢ _) := by rw [Measure.prod_prod,measure_univ,one_mul]
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h

end TetrominoDeposition.Exchange.Weights
