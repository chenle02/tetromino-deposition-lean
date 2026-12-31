/-
Le Chen. Second statement. Clean pairs of views under exchanges and fillings. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsTarget
public import TetrominoDeposition.Shells.ClockLaw.Window
public import TetrominoDeposition.Cell.SwapAlgebra

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.Ops

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill exchangeAt fillAt)

variable {x y : RecordZ} {X Y : AxisZ} {W Z v : Copies} {a a' : ℝ} {b c : Horizon}

/-! ### One record -/

lemma splice_mix (hx : ∀ p, x p 0 = 0) (hy : ∀ p, y p 0 = 0) : splice b x y = mix 0 b x y := by
  have h0 : ∀ q, (0 : Horizon) q ≤ b q := fun _ => zero_le
  funext p t
  rw [mix_apply h0]
  simp [splice,hx,hy]

lemma splice_jump (hx : Simple x) (hy : Simple y) (p : Tag) (t : ℝ≥0) :
    Jump (splice b x y) p t ↔ if t ≤ b p then Jump y p t else Jump x p t := by
  have h0 : ∀ q, (0 : Horizon) q ≤ b q := fun _ => zero_le
  rw [splice_mix (fun p => (hx.channel p).zero) fun p => (hy.channel p).zero,mix_jump h0 hx hy]
  by_cases ht : 0 < t
  · simp [ht]
  · simp [Jump,ht]

lemma splice_simple (hx : Simple x) (hy : Simple y) (hd : ∀ p q t, Jump x p t → ¬ Jump y q t) :
    Simple (splice b x y) := by
  rw [splice_mix (fun p => (hx.channel p).zero) fun p => (hy.channel p).zero]
  exact hx.mix (fun _ => zero_le) hy hd

/-! ### One axis -/

lemma axis_simple : RegularAxis X ↔ Simple X.1 ∧ Simple X.2 :=
  regular_iff.trans ⟨fun h => ⟨simple_of_half h.1,simple_of_half h.2⟩,fun h => ⟨h.1.half,h.2.half⟩⟩

lemma launch_jump (hX : RegularAxis X) (t : ℝ) (k : Tag) :
    Launch X t k ↔ if 0 < t then Jump X.1 k t.toNNReal else Jump X.2 k (-t).toNNReal := by
  obtain ⟨h1,h2⟩ := regular_iff.mp hX
  unfold Launch
  split_ifs with h
  · simpa [h,abs_of_pos h] using h1.ring k t.toNNReal
  · simpa [h,abs_of_nonpos (not_lt.mp h)] using h2.ring k (-t).toNNReal

lemma launch_unique (hX : RegularAxis X) {t : ℝ} {k k' : Tag} (h : Launch X t k)
    (h' : Launch X t k') : k = k' := by
  rw [launch_jump hX] at h h'
  split_ifs at h h'
  · exact (axis_simple.mp hX).1.apart _ _ _ h h'
  · exact (axis_simple.mp hX).2.apart _ _ _ h h'

lemma launch_zero (hX : RegularAxis X) (k : Tag) : ¬ Launch X 0 k := by
  rw [launch_jump hX,ite_eq_right (lt_irrefl _)]
  intro h
  simpa using h.1

lemma jump_first (hX : RegularAxis X) (p : Tag) (t : ℝ≥0) : Jump X.1 p t ↔ 0 < t ∧ Launch X t p := by
  by_cases h : 0 < t
  · rw [launch_jump hX]; simp [h]
  · simp [Jump,h]

lemma jump_second (hX : RegularAxis X) (p : Tag) (t : ℝ≥0) : Jump X.2 p t ↔ Launch X (-(t:ℝ)) p := by
  have h : ¬ (0:ℝ) < -(t:ℝ) := not_lt.mpr (neg_nonpos.mpr t.2)
  rw [launch_jump hX,ite_eq_right h,neg_neg,Real.toNNReal_coe]

/-- A splice of two clocks without a common launch time. -/
lemma refill_regular (hX : RegularAxis X) (hY : RegularAxis Y)
    (hd : ∀ t k k', Launch X t k → ¬ Launch Y t k') : RegularAxis (refill b X Y) := by
  obtain ⟨h1,h2⟩ := axis_simple.mp hX
  obtain ⟨k1,k2⟩ := axis_simple.mp hY
  refine axis_simple.mpr ⟨splice_simple h1 k1 fun p q t h k => ?_,splice_simple h2 k2 fun p q t h k => ?_⟩
  · exact hd t p q ((jump_first hX p t).mp h).2 ((jump_first hY q t).mp k).2
  · exact hd _ p q ((jump_second hX p t).mp h) ((jump_second hY q t).mp k)

lemma refill_launch (hX : RegularAxis X) (hY : RegularAxis Y) (h : RegularAxis (refill b X Y))
    (t : ℝ) (k : Tag) :
    Launch (refill b X Y) t k ↔ if |t| ≤ b k then Launch Y t k else Launch X t k := by
  obtain ⟨h1,h2⟩ := axis_simple.mp hX
  obtain ⟨k1,k2⟩ := axis_simple.mp hY
  rw [launch_jump h,launch_jump hX,launch_jump hY]
  by_cases ht : 0 < t
  · have e : t.toNNReal ≤ b k ↔ |t| ≤ b k := by rw [Real.toNNReal_le_iff_le_coe,abs_of_pos ht]
    simp only [ht,ite_true,refill,splice_jump h1 k1,e]
  · have e : (-t).toNNReal ≤ b k ↔ |t| ≤ b k := by
      rw [Real.toNNReal_le_iff_le_coe,abs_of_nonpos (not_lt.mp ht)]
    simp only [ht,ite_false,refill,splice_jump h2 k2,e]

lemma empty_axis : RegularAxis 0 := axis_simple.mpr ⟨simple_zero,simple_zero⟩

lemma empty_launch (t : ℝ) (k : Tag) : ¬ Launch 0 t k := by
  rw [launch_jump empty_axis]
  split_ifs
  · exact not_jump_zero _ _
  · exact not_jump_zero _ _

/-- Two regular axes with the same launches agree. -/
lemma axis_ext (hX : RegularAxis X) (hY : RegularAxis Y) (h : ∀ t k, Launch X t k ↔ Launch Y t k) :
    X = Y := by
  obtain ⟨h1,h2⟩ := axis_simple.mp hX
  obtain ⟨k1,k2⟩ := axis_simple.mp hY
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · refine Channel.ext (h1.channel p) (k1.channel p) fun t ht => ?_
    have := (jump_first hX p t).trans ((and_congr_right fun _ => h t p).trans (jump_first hY p t).symm)
    simpa only [Jump,ht,true_and] using this
  · refine Channel.ext (h2.channel p) (k2.channel p) fun t ht => ?_
    have := (jump_second hX p t).trans ((h _ p).trans (jump_second hY p t).symm)
    simpa only [Jump,ht,true_and] using this

/-! ### Two views -/

/-- The pairs of views of good points whose cuts are at the clock times a and a'. -/
def Views (a a' : ℝ) : Set Copies := {W | (RegularAxis W.1 ∧ RegularAxis W.2) ∧ Clean a a' W}

lemma exchange_views (hW : W ∈ Views a a') : exchangeAt b W ∈ Views a a' := by
  obtain ⟨⟨h1,h2⟩,hq,hd⟩ := hW
  have hd' : ∀ t k k', Launch W.2 t k → ¬ Launch W.1 t k' := fun t k k' h h' => hd t k' k h' h
  have r1 := refill_regular (b := b) h1 h2 hd
  have r2 := refill_regular (b := b) h2 h1 hd'
  have l1 := refill_launch h1 h2 r1
  have l2 := refill_launch h2 h1 r2
  refine ⟨⟨r1,r2⟩,fun k => ?_,fun t k k' h h' => ?_⟩
  · obtain ⟨q1,q2,q3,q4⟩ := hq k
    simp only [exchangeAt,l1,l2]
    refine ⟨?_,?_,?_,?_⟩ <;> split_ifs <;> assumption
  · replace h := (l1 t k).mp h
    replace h' := (l2 t k').mp h'
    split_ifs at h h' with e e' e'
    · exact hd t _ _ h' h
    · obtain rfl := launch_unique h2 h h'
      exact e' e
    · obtain rfl := launch_unique h1 h h'
      exact e e'
    · exact hd t _ _ h h'

lemma exchange_iff : exchangeAt b W ∈ Views a a' ↔ W ∈ Views a a' :=
  ⟨fun h => Cell.exchange_twice b W ▸ exchange_views h,exchange_views⟩

lemma clear_views (hW : W ∈ Views a a') : fillAt b W 0 ∈ Views a a' := by
  obtain ⟨⟨h1,h2⟩,hq,hd⟩ := hW
  have r1 := refill_regular (b := b) h1 empty_axis fun t _ k _ => empty_launch t k
  have r2 := refill_regular (b := b) h2 empty_axis fun t _ k _ => empty_launch t k
  have l1 {t : ℝ} {k : Tag} (h : Launch (refill b W.1 0) t k) : Launch W.1 t k := by
    rw [refill_launch h1 empty_axis r1] at h
    split_ifs at h
    · exact absurd h (empty_launch t k)
    · exact h
  have l2 {t : ℝ} {k : Tag} (h : Launch (refill b W.2 0) t k) : Launch W.2 t k := by
    rw [refill_launch h2 empty_axis r2] at h
    split_ifs at h
    · exact absurd h (empty_launch t k)
    · exact h
  exact ⟨⟨r1,r2⟩,fun k => ⟨fun h => (hq k).1 (l1 h),fun h => (hq k).2.1 (l1 h),
    fun h => (hq k).2.2.1 (l2 h),fun h => (hq k).2.2.2 (l2 h)⟩,fun t k k' h h' => hd t k k' (l1 h) (l2 h')⟩

lemma splice_two (h : b ≤ c) (x y v w : RecordZ) :
    splice b (splice c x y) w = splice c (splice b x v) (splice b y w) := by
  funext p t
  simp only [splice,min_assoc,min_eq_left (h p),min_eq_right (h p)]
  omega

/-- A filling inside the hole of an exchange. -/
lemma two_holes (h : b ≤ c) (Z v : Copies) :
    fillAt b (exchangeAt c Z) v.swap = exchangeAt c (fillAt b Z v) := by
  simp only [fillAt,exchangeAt,refill,Prod.fst_swap,Prod.snd_swap]
  rw [← splice_two h,← splice_two h,← splice_two h,← splice_two h]

/-! ### The point with given views -/

section Lift

variable {C : ℝ → ℤ → AxisZ → AxisZ}
  (hC : ∀ a d X, RegularAxis X → RegularAxis (C a d X) ∧
    ∀ t i e, Launch (C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e))
include hC

lemma lift_quiet (a : ℝ) (d : ℤ) (hX : RegularAxis X) (k : Tag) : ¬ Launch (C (-a) (-d) X) a k := by
  obtain ⟨i,e⟩ := k
  rw [(hC _ _ _ hX).2,add_neg_cancel]
  exact fun h => launch_zero hX _ h.2

/-- There and back, when no launch falls on time zero. -/
lemma lift_view (a : ℝ) (d : ℤ) (hX : RegularAxis X) (hq : ∀ k, ¬ Launch X (-a) k) :
    C a d (C (-a) (-d) X) = X := by
  have h := hC (-a) (-d) X hX
  refine axis_ext (hC a d _ h.1).1 hX fun t ⟨i,e⟩ => ?_
  rw [(hC a d _ h.1).2,h.2,add_neg_cancel_right,add_neg_cancel_right]
  refine ⟨fun k => k.2.2,fun k => ⟨?_,?_,k⟩⟩
  · rintro rfl
    exact launch_zero hX _ k
  · intro h0
    exact hq _ (eq_neg_of_add_eq_zero_left h0 ▸ k)

lemma view_lift (a : ℝ) (d : ℤ) (hX : RegularAxis X) (hq : ∀ k, ¬ Launch X a k) :
    C (-a) (-d) (C a d X) = X := by
  have := lift_view hC (-a) (-d) hX (by simpa using hq)
  simpa using this

end Lift

end TetrominoDeposition.Exchange.Ops
