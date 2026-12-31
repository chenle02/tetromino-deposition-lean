/-
Le Chen. Count moments. From the bounds on paths near an origin to the evidence at the
centre of the grid. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsCarry
public import TetrominoDeposition.Exchange.CutsTests
public import TetrominoDeposition.Shells.Count.Witness
public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Count.ReadWindow

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Cell (AxisZ)
open Variables (BoundedPaths Connections LongPaths Separated nearTime nearSite Controlled)

/-- The three bounds at one scale: long paths with a visit, connections between
their positions, and the range of these connections. -/
structure Near (Y : AxisZ) (v r w b L₁ L₂ L₃ R : ℝ) : Prop where
  long : ∃ δ, LongPaths Y none v r w b 30 1 L₁ δ 1 R
  link : ∃ δ, Connections Y none v r w b 30 (L₁+6) 1 L₂ δ 1
  range : ∃ δ, BoundedPaths Y none v r w b 30 (L₁+6) (L₂+1) L₃ δ 1

variable {X Y : AxisZ} {v r w b L₁ L₂ L₃ R : ℝ}

/-- A connection of bounded cost and range. -/
lemma Near.connect (h : Near Y v r w b L₁ L₂ L₃ R) (hb : 0 < b) {a c : Layer} {i y : ℤ}
    (hs : Separated none r w 30 (L₁+6) 1 a c i y) :
    ∃ q, Endpoints Y none a c i y q ∧ q.cost v ≤ L₂*b ∧
      ∀ e, q.On none e → |(q.site e:ℝ)| ≤ L₃*w := by
  obtain ⟨_,h2⟩ := h.link
  obtain ⟨_,h3⟩ := h.range
  obtain ⟨⟨m,hm,hmb⟩,-⟩ := h2 a c i y hs
  obtain ⟨-,-,ta,tc,-,si,-⟩ := hs
  rcases hm with ⟨-,h0⟩ | ⟨q,hq,he,-⟩
  · exact absurd h0 WithTop.coe_ne_top
  have hc : q.cost v = m := (WithTop.coe_injective he).symm
  have hcb : q.cost v ≤ L₂*b := hc ▸ (le_abs_self m).trans hmb
  refine ⟨q,hq,hcb,fun e he' => ?_⟩
  obtain ⟨⟨hv,hf,hl⟩,hst,-⟩ := hq
  have hco := (h3 q hv (hf ▸ ta) (hl ▸ tc) (.inl (hst ▸ si))).2.2 (by linarith)
  have te : nearTime (30*r) e := by
    have h1 := Interior.time_mono he'.2.1
    have h2 := Interior.time_mono he'.2.2
    rw [hf] at h1
    rw [hl] at h2
    exact abs_le.mpr ⟨(abs_le.mp ta).1.trans h1,h2.trans (abs_le.mp tc).2⟩
  exact hco.1 e he' te

variable {N β ℓ t C : ℝ} {i x : ℤ} {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {p : History}

lemma ordinary_before (s : ℝ) : Variables.ordinary (before s) = before s := by
  refine ite_eq_right fun h => ?_
  have : (0:Fin 3) = 1 := congrArg (fun c : Layer => (ofLex c).2) h
  exact absurd this (by decide)

lemma ordinary_after (s : ℝ) : Variables.ordinary (after s) = after s := by
  refine ite_eq_right fun h => ?_
  have : (2:Fin 3) = 1 := congrArg (fun c : Layer => (ofLex c).2) h
  exact absurd this (by decide)

/-- The position and the costs of a near maximal path which passes the origin. -/
lemma Near.control (h : Near Y v r w b L₁ L₂ L₃ R) (hY : Rel (-(i:ℝ)) x X Y)
    (hr : 1 ≤ r) (hi : 30*r ≤ i) (hN : (i:ℝ) ≤ N) (hNR : N ≤ R)
    (hs : ∀ k, |((site k - x:ℤ):ℝ)| ≤ R) (hβ : β ≤ b) (hℓ : ℓ ≤ w)
    (hp : Contender (whole N X) (Free site offer) β p)
    (ht : t ∈ Icc (i:ℝ) (i+1)) (hn : ∃ c, p.On none c ∧ time c = t ∧ |(p.site c:ℝ)-x| ≤ ℓ) :
    ∃ δ, Controlled (carry (-(i:ℝ)) x p) none v (30*r) (L₁*w) (L₁*b) δ (1*w) := by
  obtain ⟨δ,h1⟩ := h.long
  have hc := carry_contender hY hp
  obtain ⟨_,⟨M,s,hM,hs',rfl⟩,hd⟩ := hc
  obtain ⟨c,hc,hct,hcs⟩ := hn
  have hf : (carry (-(i:ℝ)) x p).first = before (0+-(i:ℝ)) := hs'.1.2.1
  have hl : (carry (-(i:ℝ)) x p).last = after (N+-(i:ℝ)) := hs'.1.2.2
  have hi0 : 0 ≤ (i:ℝ) := by linarith
  refine ⟨δ*r,h1 m (fun k => site k - x) offer hs _ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [History.duration,hf,hl]
    change r ≤ N+-(i:ℝ) - (0+-(i:ℝ))
    linarith
  · rw [History.duration,hf,hl]
    change N+-(i:ℝ) - (0+-(i:ℝ)) ≤ R
    linarith
  · rw [hf]
    change 0+-(i:ℝ) ≤ 0
    linarith
  · rw [hl]
    change 0 ≤ N+-(i:ℝ)
    linarith
  · refine ⟨M,s,?_,?_,by linarith⟩
    · rw [hf,hl,ordinary_before,ordinary_after]
      exact hM
    · rw [hf,hl]
      exact hs'
  · refine ⟨_,carry_on hc,?_,?_⟩
    · rw [nearTime,time_move,hct,abs_le]
      constructor <;> linarith [ht.1,ht.2]
    · rw [nearSite,carry_site]
      push_cast
      linarith

/-- The evidence at the centre of the grid. -/
theorem evidence_of (h : Near Y v r w b L₁ L₂ L₃ R) (hY : Rel (-(i:ℝ)) x X Y)
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hb : 0 < b) (hi : 30*r ≤ i) (hN : (i:ℝ) ≤ N) (hNR : N ≤ R)
    (hL₁ : 0 ≤ L₁) (h1 : L₁+2 ≤ C) (h2 : L₂ ≤ C) (h3 : L₃+2 ≤ C)
    (hβ : β ≤ b) (hℓ : ℓ ≤ w) (ht : t ∈ Icc (i:ℝ) (i+1))
    {k : Bool → ℕ} {sites : ∀ j, Fin (k j) → ℤ} {offers : ∀ j, Fin (k j) → ℝ}
    (hs : ∀ j n, |((sites j n - x:ℤ):ℝ)| ≤ R) {q : Bool → History}
    (hE : Early t (q false) (q true))
    (hq : ∀ j, Contender (whole N X) (Free (sites j) (offers j)) β (q j) ∧
      ∃ c, (q j).On none c ∧ time c = t ∧ |((q j).site c:ℝ)-x| ≤ ℓ) :
    Evidence v N r b w C (centre r w i x) X
      (fun j => (top (sites j) (offers j),fun _ => ↑(0:ℝ))) := by
  set z := centre r w i x with hz
  have hr0 : 0 < r := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨z1,z2⟩ := centre_time (W := w) hr0 i x
  rw [← hz] at z1 z2
  have z3 : |(x:ℝ)-z.2| ≤ 2*w := by
    have c1 := Int.ceil_lt_add_one w
    have c0 : 0 < (⌈w⌉:ℝ) := hw0.trans_le (Int.le_ceil w)
    have e1 := Int.floor_le ((x:ℝ)/⌈w⌉)
    have e2 := Int.lt_floor_add_one ((x:ℝ)/⌈w⌉)
    rw [le_div_iff₀ c0] at e1
    rw [div_lt_iff₀ c0] at e2
    change |(x:ℝ)-⌈w⌉*⌊(x:ℝ)/⌈w⌉⌋| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  have hC : 0 ≤ C := by linarith
  have wide {L y : ℝ} (hL : L+2 ≤ C) (hy : |y-x| ≤ L*w) : |y-z.2| ≤ C*w := by
    have e : y-z.2 = (y-x)+(x-z.2) := by ring
    have : (L+2)*w ≤ C*w := mul_le_mul_of_nonneg_right hL hw0.le
    rw [e]
    linarith [abs_add_le (y-x) (x-z.2)]
  choose δ hc using fun j => h.control hY hr hi hN hNR (hs j) hβ hℓ (hq j).1 ht (hq j).2
  have near {c : Layer} (l : time c ∈ Icc (i-30*r) (i+30*r)) :
      nearTime (30*r) (moveLayer (-(i:ℝ)) c) := by
    rw [nearTime,time_move,abs_le]
    constructor <;> linarith [l.1,l.2]
  have pos {j : Bool} {c : Layer} (o : (q j).On none c) (l : time c ∈ Icc (i-30*r) (i+30*r)) :
      |((q j).site c:ℝ)-x| ≤ L₁*w := by
    have := (hc j).1 _ (carry_on o) (near l)
    rw [nearSite,carry_site] at this
    push_cast at this
    exact this
  refine ⟨q,fun c hct => hE c (by linarith [ht.1]),fun j => ⟨contender_top.mpr
    (contender_mono (by nlinarith) (hq j).1),fun c o l => wide h1 (pos o ?_),?_⟩⟩
  · exact ⟨by linarith [l.1],by linarith [l.2]⟩
  obtain ⟨⟨_,⟨_,_,_,⟨hw',_⟩,_⟩,_⟩,-⟩ := hq j
  set a := before (z.1-2*r) with ha
  set e := after (z.1+2*r) with he
  have oa : (q j).On none a := (whole_on hw').mpr ⟨.inl rfl,by
    change z.1-2*r ∈ _; constructor <;> linarith⟩
  have oe : (q j).On none e := (whole_on hw').mpr ⟨.inr (.inl rfl),by
    change z.1+2*r ∈ _; constructor <;> linarith⟩
  have la : time a ∈ Icc (i-30*r) (i+30*r) := by
    change z.1-2*r ∈ _; constructor <;> linarith
  have le : time e ∈ Icc (i-30*r) (i+30*r) := by
    change z.1+2*r ∈ _; constructor <;> linarith
  have hae : a ≤ e := Prod.Lex.le_iff.mpr (.inl (by
    change z.1-2*r < z.1+2*r; linarith))
  refine ⟨?_,fun c lc y hy => ?_⟩
  · have h4 := ((hc j).2 _ _ (carry_on oa) (carry_on oe) (moveLayer_le.mpr hae)
      (near la) (near le)).1
    rw [carry_restrict,carry_cost] at h4
    have e1 : ((q j).restrict a e).centered v = -((q j).restrict a e).cost v := by
      rw [History.centered,History.cost]; ring
    have : L₁*b ≤ C*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
    change ((q j).restrict a e).centered v ≤ _
    rw [e1]
    linarith [(abs_le.mp h4).1]
  have lt : time c ∈ Icc (i-30*r) (i+30*r) := ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
  have ny : |((y-x:ℤ):ℝ)| ≤ (L₁+6)*w := by
    have h5 : |(y:ℝ)-z.2| ≤ 4*w := hy.2
    have e2 : ((y-x:ℤ):ℝ) = (y-z.2)-(x-z.2) := by push_cast; ring
    rw [e2]
    nlinarith [abs_sub (a := (y:ℝ)-z.2) (b := (x:ℝ)-z.2)]
  have np {c' : Layer} (o : (q j).On none c') (l : time c' ∈ Icc (i-30*r) (i+30*r)) :
      |(((q j).site c'-x:ℤ):ℝ)| ≤ (L₁+6)*w := by
    have := pos o l
    push_cast
    nlinarith
  have back {c₁ c₂ : Layer} {y₁ y₂ : ℤ} (l₁ : IsLayer none c₁) (l₂ : IsLayer none c₂)
      (t₁ : time c₁ ∈ Icc (i-30*r) (i+30*r)) (t₂ : time c₂ ∈ Icc (i-30*r) (i+30*r))
      (g : r ≤ time c₂ - time c₁) (n₁ : |((y₁-x:ℤ):ℝ)| ≤ (L₁+6)*w)
      (n₂ : |((y₂-x:ℤ):ℝ)| ≤ (L₁+6)*w) : Link v b w C z.2 X c₁ c₂ y₁ y₂ := by
    obtain ⟨u,u1,u2,u3⟩ := h.connect hb (a := moveLayer (-(i:ℝ)) c₁) (c := moveLayer (-(i:ℝ)) c₂)
      (i := y₁-x) (y := y₂-x) ⟨moveLayer_isLayer l₁,moveLayer_isLayer l₂,near t₁,near t₂,by
        rw [time_move,time_move]; linarith,n₁,n₂⟩
    have u4 := carry_endpoints hY.symm u1
    rw [moveLayer_neg,moveLayer_neg,sub_neg_eq_add,sub_neg_eq_add,sub_add_cancel,
      sub_add_cancel] at u4
    refine ⟨_,u4,fun o ho => ?_,?_⟩
    · obtain ⟨o',h6,rfl⟩ := carry_of_on ho
      rw [carry_site]
      refine wide h3 (L := L₃) ?_
      push_cast
      simpa using u3 o' h6
    · rw [carry_cost]
      exact u2.trans (mul_le_mul_of_nonneg_right h2 hb.le)
  constructor
  · refine back (.inl rfl) lc la lt ?_ (np oa la) ny
    change r ≤ time c - (z.1-2*r)
    linarith [hy.1.1]
  · refine back lc (.inr (.inl rfl)) lt le ?_ ny (np oe le)
    change r ≤ z.1+2*r - time c
    linarith [hy.1.2]

end TetrominoDeposition.Exchange.Moments
