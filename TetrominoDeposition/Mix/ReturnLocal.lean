/-
Le Chen. Towards the second test of L:mix-n-f08. Three parts that do not
use the statement: the rate depends on the fraction alone; a failure of an exclusion in one
field is a failure in every field with the same box, or that field has a long route; the
chance of a long route. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ReturnMarginal
public import TetrominoDeposition.Mix.LocalRoute
public import TetrominoDeposition.Mix.RedrawClosure
public import TetrominoDeposition.Ages.GapSame

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time ring regular good)
open Ages (Diagram)

universe v

/-! ### The rate and the fraction -/

section Rate

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {X : Diagram S} {Y : Diagram T}

lemma gain_same (e : X.α = Y.α) (b : ℝ) (m : ℕ) : gainChance X b m = gainChance Y b m := by
  unfold gainChance
  rw [Diagram.speed_same X Y e, measureReal_def, measureReal_def]
  exact congrArg _ ((Diagram.flat_same e (m:ℝ)).measure_mem_eq measurableSet_Ici)

/-- The rate depends on the fraction alone. -/
lemma rate_same (e : X.α = Y.α) (b : ℝ) : stickyRate X b = stickyRate Y b := by
  unfold stickyRate gainCost
  simp only [gain_same e]

end Rate

/-! ### Locality -/

variable {n m : Counts} {w u : Noise} {A B a s t v : Time} {Z : Set ℤ} {x y x₀ : ℤ} {q r : ℝ}
  {e : Bool} {c : List ℤ}

/-- A route whose sites are in the box is a route of every field with that box. -/
lemma NoiseRoute.boxed (h : SameInBox Z A B n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (ha : A ≤ a)
    (p : NoiseRoute r n w a e t x c y q) (hat : a ≤ t) (ht : t ≤ B)
    (near : ∀ z : ℤ, |z - x| ≤ c.length → z ∈ Z) : NoiseRoute r m u a e t x c y q := by
  induction p with
  | @stop e t x no =>
    have hx : x ∈ Z := near x (by simp)
    have h1 := h.top hw hu hx ⟨ha.trans hat,ht⟩ e
    have h2 := ((h x hx).1 a ⟨ha,hat.trans ht⟩).2
    rw [show topValue e (w x) t - w x a = topValue e (u x) t - u x a by linarith]
    refine NoiseRoute.stop fun v hv hr => no v hv ?_
    have := window_mem hv
    exact (h.ring_iff hn hm hx ⟨ha.trans_lt this.1,this.2.trans ht⟩).mpr hr
  | @step e t x s i rest y q hs hit last hi tail ih =>
    have hx : x ∈ Z := near x (by rw [sub_self, abs_zero]; positivity)
    have hm1 := window_mem hs
    have hsB : s ≤ B := hm1.2.trans ht
    have h3 := h.top hw hu hx ⟨ha.trans hat,ht⟩ e
    have h4 := ((h x hx).1 s ⟨ha.trans hm1.1.le,hsB⟩).2
    rw [show topValue e (w x) t - w x s = topValue e (u x) t - u x s by linarith]
    refine NoiseRoute.step hs ((h.ring_iff hn hm hx ⟨ha.trans_lt hm1.1,hsB⟩).mp hit)
      (fun v hv hr => ?_) hi (ih hm1.1.le hsB fun z hz => near z ?_)
    · have := window_mem hv
      exact last v hv ((h.ring_iff hn hm hx ⟨ha.trans_lt this.1,this.2.trans ht⟩).mpr hr)
    · have h1 : |i| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> simp
      have h2 := abs_add_le (z - (x + i)) i
      rw [show z - (x + i) + i = z - x by ring] at h2
      rw [List.length_cons]
      push_cast
      linarith

/-- Some route from the top b, at a site within W of x₀, has more than J steps in the slab. -/
def LongRoute (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (W : ℝ) (J : ℕ) : Prop :=
  ∃ (x : ℤ) (s : Time) (c : List ℤ) (y : ℤ) (q : ℝ), |(x:ℝ) - x₀| ≤ W ∧ s ∈ Icc a b ∧
    NoiseRoute 0 n w s true b x c y q ∧ J < c.length

/-- A long route from any age gives one from the top. -/
lemma long_top {b : Time} {W : ℝ} {J : ℕ} (hn : regular n) (ha : a ≤ s) (ht : t ≤ b)
    (ho : before e s t) (hx : |(x:ℝ) - x₀| ≤ W) (h : NoiseRoute r n w s e t x c y q)
    (hJ : J < c.length) : LongRoute n w a b x₀ W J := by
  have hst := before_le ho
  obtain ⟨q₁,h₁⟩ := h.unpaid
  obtain ⟨k,q₀,h₀⟩ := stay_path hn w t x true b
  obtain ⟨c',q₂,hc,h₂⟩ : ∃ c' q₂, J < List.length c' ∧ NoiseRoute 0 n w s true t x c' y q₂ := by
    cases e with
    | true => exact ⟨c,q₁,hJ,h₁⟩
    | false =>
      by_cases hr : ring n x t
      · exact ⟨0 :: c,q₁,by rw [List.length_cons]; omega,h₁.close_ring hr ho⟩
      · exact ⟨c,_,hJ,h₁.close_quiet hr⟩
  exact ⟨x,s,_,y,_,hx,⟨ha,hst.trans ht⟩,h₀.join (show t ≤ b from ht) hst h₂,by
    rw [List.length_append]; omega⟩

section Fail

variable {b : Time} {d g G W : ℝ} {J : ℕ}

/-- One piece moves to the other field, or the other field has a long route. -/
lemma piece_moves (h : SameInBox Z a b n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i))
    (near : ∀ x z : ℤ, |(x:ℝ) - x₀| ≤ W → |z - x| ≤ J → z ∈ Z)
    (p : HighPiece d n w a b x₀ W g G s e t x c y q) :
    (c.length ≤ J ∧ HighPiece d m u a b x₀ W g G s e t x c y q) ∨ LongRoute m u a b x₀ W J := by
  have hst := before_le p.order
  rcases le_or_gt c.length J with hc | hc
  · exact Or.inl ⟨hc,p.low,p.high,p.order,p.start,p.stop,
      p.route.boxed h hn hm hw hu p.low hst p.high fun z hz =>
        near x z p.start (hz.trans (by exact_mod_cast hc)),p.earns⟩
  · obtain ⟨q',k⟩ := p.route.unpaid
    obtain ⟨c',y',q₂,hc',k'⟩ := (k.transfer h hn hm hw hu p.low hst p.high J
      fun z hz => near x z p.start hz).2 hc
    exact Or.inr (long_top hm p.low p.high p.order p.start k' hc')

/-- A visit of a short route moves to the other field. -/
lemma visit_moves {z : ℤ} (h : SameInBox Z a b n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (ha : a ≤ s) (ht : t ≤ b)
    (near : ∀ z : ℤ, |z - x| ≤ J → z ∈ Z) (hc : c.length ≤ J)
    (p : Visits d n w s e t x c y q v z) : Visits d m u s e t x c y q v z := by
  obtain ⟨c₁,c₂,q₁,q₂,hcc,hq,hsv,hvt,k₁,k₂⟩ := p
  have hl : c₁.length + c₂.length ≤ J := by rw [← List.length_append, ← hcc]; exact hc
  have hvt' := before_le hvt
  have reach : |z - x| ≤ (c₁.length : ℤ) := by
    have := k₁.reach
    exact_mod_cast this
  refine ⟨c₁,c₂,q₁,q₂,hcc,hq,hsv,hvt,
    k₁.boxed h hn hm hw hu (ha.trans hsv.le) hvt' ht fun z' hz => near z' (hz.trans (by omega)),
    k₂.boxed h hn hm hw hu ha hsv.le (hvt'.trans ht) fun z' hz => near z' ?_⟩
  have := abs_sub_le z' z x
  omega

/-- The first exclusion fails. -/
def OneFails (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (W g G : ℝ) : Prop :=
  ∃ s e t x c y q, HighPiece d n w a b x₀ W g G s e t x c y q

/-- The second exclusion fails. -/
def TwoFail (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (W g G : ℝ) : Prop :=
  ∃ a₁ e₁ t₁ x₁ c₁ y₁ q₁ a₂ e₂ t₂ x₂ c₂ y₂ q₂,
    HighPiece d n w a b x₀ W g G a₁ e₁ t₁ x₁ c₁ y₁ q₁ ∧
    HighPiece d n w a b x₀ W g G a₂ e₂ t₂ x₂ c₂ y₂ q₂ ∧
    ¬ ∃ v z, Visits d n w a₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧ Visits d n w a₂ e₂ t₂ x₂ c₂ y₂ q₂ v z

lemma one_moves (h : SameInBox Z a b n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i))
    (near : ∀ x z : ℤ, |(x:ℝ) - x₀| ≤ W → |z - x| ≤ J → z ∈ Z)
    (p : OneFails d n w a b x₀ W g G) :
    OneFails d m u a b x₀ W g G ∨ LongRoute m u a b x₀ W J := by
  obtain ⟨s,e,t,x,c,y,q,p⟩ := p
  exact (piece_moves h hn hm hw hu near p).imp (fun k => ⟨s,e,t,x,c,y,q,k.2⟩) id

lemma two_moves (h : SameInBox Z a b n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i))
    (near : ∀ x z : ℤ, |(x:ℝ) - x₀| ≤ W → |z - x| ≤ J → z ∈ Z)
    (p : TwoFail d n w a b x₀ W g G) :
    TwoFail d m u a b x₀ W g G ∨ LongRoute m u a b x₀ W J := by
  obtain ⟨a₁,e₁,t₁,x₁,c₁,y₁,q₁,a₂,e₂,t₂,x₂,c₂,y₂,q₂,p₁,p₂,no⟩ := p
  rcases piece_moves h hn hm hw hu near p₁ with ⟨l₁,k₁⟩ | k
  · rcases piece_moves h hn hm hw hu near p₂ with ⟨l₂,k₂⟩ | k
    · refine Or.inl ⟨a₁,e₁,t₁,x₁,c₁,y₁,q₁,a₂,e₂,t₂,x₂,c₂,y₂,q₂,k₁,k₂,?_⟩
      rintro ⟨v,z,h₁,h₂⟩
      exact no ⟨v,z,
        visit_moves h.symm hm hn hu hw p₁.low p₁.high (fun z hz => near _ z p₁.start hz) l₁ h₁,
        visit_moves h.symm hm hn hu hw p₂.low p₂.high (fun z hz => near _ z p₂.start hz) l₂ h₂⟩
    · exact Or.inr k
  · exact Or.inr k

end Fail

/-! ### The chance of a long route -/

lemma long_chance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {V : Ω → Noise} (h : StickyNoise P N V) (s : Time) (l D k : ℕ) (x₀ : ℤ)
    {K : ℝ} (hl : 1 ≤ l) (hk : k ≤ l) (hD : K + 12 ≤ D) :
    P {ω | LongRoute (N ω) (V ω) s (s + (l:Time)) x₀ k (D*l)} ≤
      ENNReal.ofReal (Real.exp (-(l*K))) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hk' : (k:ℝ) ≤ l := by exact_mod_cast hk
  have one (x : ℤ) (_ : x ∈ rowSites x₀ k) := long_prob h
    (show s ≤ s + (l:Time) from le_self_add) x (D*l)
  have e : 3 * (((s + (l:Time) : Time) : ℝ) - s) = 3 * (l:ℝ) := by push_cast; ring
  rw [e] at one
  refine (measure_mono ?_).trans ((union_le (rowSites x₀ k) _ one).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x,v,c,y,q,hx,hv,hr,hJ⟩
    exact ⟨x,mem_row.mpr hx,v,hv,c,y,q,hr,hJ⟩
  · have h1 := long_number (C := K + 3) (D := D) (l := l) (by linarith)
    have h2 : (((rowSites x₀ k).card : ℕ) : ℝ) ≤ Real.exp (3*l) := by
      rw [row_card]
      push_cast
      linarith [Real.add_one_le_exp (3*(l:ℝ))]
    refine (mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf

/-- The third term of the second test: with D fixed before the fraction, a route of more than D l
steps in a slab of length l has chance at most exp(-1.75 l I(b)). -/
theorem long_term (hr : UniformStickyRate.{v}) : ∃ D : ℕ, 1 ≤ D ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ), 0 < b → b ≤ 1 →
      ∀ l k : ℕ, 1 ≤ l → k ≤ l → ∀ (s : Time) (x₀ : ℤ),
        X.law {ω | LongRoute (eClocks X ω) (sNoise X ω) s (s + (l:Time)) x₀ k (D*l)} ≤
          ENNReal.ofReal (Real.exp (-(1.75 * l * stickyRate X b))) := by
  obtain ⟨σ,a,C,y₀,hσ,-,-,hC,-,-,h⟩ := hr
  obtain ⟨D,hD⟩ := exists_nat_ge (1.75 * C + 12)
  refine ⟨D,?_,fun S _ X b hb hb1 l k hl hk s x₀ => ?_⟩
  · have : (1:ℝ) ≤ D := by linarith
    exact_mod_cast this
  refine (long_chance (Bridge.stickyBridge S X).1.toStickyNoise s l D k x₀ hl hk hD).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h1 := ((h S X).2.2.2.2.1 b hb hb1).2
  have h2 : b^(1+σ) ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
  have h3 : stickyRate X b ≤ C := h1.trans (mul_le_of_le_one_right hC.le h2)
  have h4 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

end TetrominoDeposition.Mix
