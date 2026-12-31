/-
Le Chen. The jump of the translated maximum at one more launch, summed in absolute value over
the sites, has a finite mean which is uniform in the cut, the price and the mark. The
bound is applied to the clocks without the launch.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpBox
public import TetrominoDeposition.Exchange.PriceIdentity.LabelBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- The maximum after a launch of mark `m` at `a` following the translation, minus the
maximum when the launch comes first. -/
def jumpAt (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (m : Bool)
    (a : ℤ) : ℝ :=
  WithBot.unbotD 0 (kBotJ m a (PriceSample.fArr n b r hor l bp) (PriceSample.hMax n b r)
      (PriceSample.labAt n b r hor l bp)) -
    WithBot.unbotD 0 (gvBot m a (PriceSample.fArr n b r hor l bp) (PriceSample.hMax n b r)
      (PriceSample.labAt n b r hor l bp))

namespace JumpMean

variable {F F' P Q H : ℤ → WithBot ℝ} {lab lab' : ℤ → Option Bool} {a : ℤ}

/-- Entries of `P` are at most those of `Q`, up to a shift and one unit near `a`. -/
def Near (a : ℤ) (P Q : ℤ → WithBot ℝ) : Prop :=
  ∀ y, P y ≤ Q y ∨ (|y - a| ≤ 2 ∧ ∃ y', P y ≤ Q y' + 1)

/-- Sum of the continuation scores next to `a`. -/
def win (H : ℤ → WithBot ℝ) (a : ℤ) : ℝ :=
  ∑ i ∈ Finset.Icc (-2 : ℤ) 2, WithBot.unbotD 0 (H (a + i))

lemma le_win (h0 : ∀ y, 0 ≤ WithBot.unbotD 0 (H y)) {y : ℤ} (hy : |y - a| ≤ 2) :
    WithBot.unbotD 0 (H y) ≤ win H a := by
  have hm : y - a ∈ Finset.Icc (-2 : ℤ) 2 := by
    rw [abs_le] at hy
    exact Finset.mem_Icc.2 hy
  have h := Finset.single_le_sum (f := fun i : ℤ => WithBot.unbotD 0 (H (a + i)))
    (fun i _ => h0 (a + i)) hm
  simpa only [win, add_sub_cancel] using h

lemma win_nonneg (h0 : ∀ y, 0 ≤ WithBot.unbotD 0 (H y)) : 0 ≤ win H a :=
  Finset.sum_nonneg fun i _ => h0 (a + i)

lemma add_ne {x y : WithBot ℝ} (h : x + y ≠ ⊥) : x ≠ ⊥ :=
  fun hx => h (by rw [hx, WithBot.bot_add])

/-- Two arrays which are near each other have near maxima. -/
lemma gSup_near (hP : {z : ℤ | P z ≠ ⊥}.Finite) (hQ : {z : ℤ | Q z ≠ ⊥}.Finite)
    (hH : ∀ y, H y ≠ ⊥) (h0 : ∀ y, 0 ≤ WithBot.unbotD 0 (H y))
    (h : Near a P Q) (h' : Near a Q P) :
    WithBot.unbotD 0 (gSup P H) ≤ WithBot.unbotD 0 (gSup Q H) + (1 + win H a) := by
  have hw : 0 ≤ win H a := win_nonneg h0
  have hPf := range_add_left_finite H hP
  have hQf := range_add_left_finite H hQ
  by_cases hb : gSup P H = ⊥
  · have hPb : ∀ y, P y = ⊥ := fun y => by
      by_contra hy
      exact gSup_ne_bot_of_some hy (hH y) hPf hb
    have hQb : gSup Q H = ⊥ := by
      obtain ⟨y, hy⟩ := (Set.range_nonempty (fun y => Q y + H y)).csSup_mem hQf
      have hq : Q y = ⊥ := by
        rcases h' y with h1 | ⟨_, y', h1⟩
        · rw [hPb] at h1; exact le_bot_iff.1 h1
        · rw [hPb, WithBot.bot_add] at h1; exact le_bot_iff.1 h1
      change Q y + H y = gSup Q H at hy
      rw [← hy, hq, WithBot.bot_add]
    rw [hb, hQb]
    linarith
  · obtain ⟨y, hy⟩ := (Set.range_nonempty (fun y => P y + H y)).csSup_mem hPf
    change P y + H y = gSup P H at hy
    obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.1 (add_ne (hy ▸ hb))
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 (hH y)
    have key : ∀ (y' : ℤ) (c : ℝ), P y ≤ Q y' + (c : WithBot ℝ) →
        p ≤ WithBot.unbotD 0 (gSup Q H) + c - WithBot.unbotD 0 (H y') := by
      intro y' c hc
      have hqb : Q y' ≠ ⊥ := by
        intro hq
        rw [hq, WithBot.bot_add, ← hp] at hc
        exact WithBot.coe_ne_bot (le_bot_iff.1 hc)
      obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.1 hqb
      obtain ⟨k', hk'⟩ := WithBot.ne_bot_iff_exists.1 (hH y')
      obtain ⟨g, hg⟩ := WithBot.ne_bot_iff_exists.1 (gSup_ne_bot_of_some hqb (hH y') hQf)
      have hle : Q y' + H y' ≤ gSup Q H := le_csSup hQf.bddAbove ⟨y', rfl⟩
      rw [← hq, ← hk', ← hg] at hle
      rw [← hp, ← hq] at hc
      norm_cast at hle hc
      rw [← hg, ← hk']
      simp only [WithBot.unbotD_coe]
      linarith
    have hval : WithBot.unbotD 0 (gSup P H) = p + k := by
      rw [← hy, ← hp, ← hk, ← WithBot.coe_add, WithBot.unbotD_coe]
    have hkv : WithBot.unbotD 0 (H y) = k := by rw [← hk, WithBot.unbotD_coe]
    rw [hval]
    rcases h y with h1 | ⟨hn, y', h1⟩
    · have h2 := key y 0 (by simpa using h1)
      rw [hkv] at h2
      linarith
    · have h2 := key y' 1 (by simpa using h1)
      have h3 := h0 y'
      have h4 := le_win h0 hn
      rw [hkv] at h4
      linarith

lemma gSup_abs (hP : {z : ℤ | P z ≠ ⊥}.Finite) (hQ : {z : ℤ | Q z ≠ ⊥}.Finite)
    (hH : ∀ y, H y ≠ ⊥) (h0 : ∀ y, 0 ≤ WithBot.unbotD 0 (H y))
    (h : Near a P Q) (h' : Near a Q P) :
    |WithBot.unbotD 0 (gSup P H) - WithBot.unbotD 0 (gSup Q H)| ≤ 1 + win H a := by
  have h1 := gSup_near hP hQ hH h0 h h'
  have h2 := gSup_near hQ hP hH h0 h' h
  rw [abs_le]
  constructor <;> linarith

lemma le_add_one (x : WithBot ℝ) : x ≤ x + 1 := by
  rw [add_comm]
  exact le_one_add_self x

/-- A change of entries and labels next to `a` keeps the translated arrays near. -/
lemma shift_near (hf : ∀ x, ¬ |x - a| ≤ 1 → F' x = F x ∧ lab' x = lab x)
    (hv : ∀ x, ∃ x', F' x ≤ F x' + 1) :
    Near a (PriceSample.shiftArr F' lab') (PriceSample.shiftArr F lab) := by
  intro y
  by_cases hy : |y - a| ≤ 2
  · refine Or.inr ⟨hy, ?_⟩
    have hx : ∀ x, ∃ y', F' x ≤ PriceSample.shiftArr F lab y' + 1 := fun x => by
      obtain ⟨x', h1⟩ := hv x
      obtain ⟨y', h2⟩ := F_le_shiftArr_le (F := F) (lab := lab) x'
      exact ⟨y', h1.trans (add_le_add_left h2 1)⟩
    rcases shiftArr_eq_opts (F := F') (lab := lab') y with h | h | h
    · exact ⟨y, by rw [h]; exact bot_le⟩
    · obtain ⟨y', h1⟩ := hx y; exact ⟨y', by rw [h]; exact h1⟩
    · obtain ⟨y', h1⟩ := hx (y + 1); exact ⟨y', by rw [h]; exact h1⟩
  · left
    rw [abs_le, not_and_or] at hy
    have h1 := hf y (by rw [abs_le]; omega)
    have h2 := hf (y + 1) (by rw [abs_le]; omega)
    rw [shiftArr_congr_at h1.1 h2.1 h1.2 h2.2]

lemma launchArr_le (a x : ℤ) (F : ℤ → WithBot ℝ) :
    ∃ x', PriceSample.launchArr a F x ≤ F x' + 1 := by
  by_cases h1 : x = a
  · exact ⟨a, by rw [h1, launchArr_at]⟩
  by_cases h2 : x = a - 1 ∨ x = a + 1
  · rw [launchArr_ne_of_ne h1 h2]
    rcases le_total (F x) (F a) with h | h
    · exact ⟨a, by rw [max_eq_right h]; exact le_add_one _⟩
    · exact ⟨x, by rw [max_eq_left h]; exact le_add_one _⟩
  · push Not at h2
    exact ⟨x, by rw [launchArr_far h1 h2.1 h2.2]; exact le_add_one _⟩

lemma le_stayUp (a x : ℤ) (F : ℤ → WithBot ℝ) : F x ≤ stayUp a F x := by
  unfold stayUp
  split_ifs with h
  · rw [h]; exact le_add_one _
  · exact le_rfl

lemma stayUp_le (a x : ℤ) (F : ℤ → WithBot ℝ) : stayUp a F x ≤ F x + 1 := by
  unfold stayUp
  split_ifs with h
  · rw [h]
  · exact le_add_one _

lemma jUp_le (m : Bool) (a x : ℤ) (F : ℤ → WithBot ℝ) : ∃ x', jUp m a F x ≤ F x' + 1 := by
  cases m
  · exact ⟨x, stayUp_le a x F⟩
  · exact launchArr_le a x F

lemma le_jUp (m : Bool) (a x : ℤ) (F : ℤ → WithBot ℝ) : F x ≤ jUp m a F x := by
  cases m
  · exact le_stayUp a x F
  · exact le_launchArr_self a x F

lemma jUp_far (m : Bool) {x : ℤ} (hx : ¬ |x - a| ≤ 1) (F : ℤ → WithBot ℝ) :
    jUp m a F x = F x := by
  rw [abs_le] at hx
  cases m
  · rw [jUp_false]; unfold stayUp; rw [ite_eq_right (by omega)]
  · rw [jUp_true]; exact launchArr_far (by omega) (by omega) (by omega) F

lemma gvLab_far (m : Bool) {x : ℤ} (hx : ¬ |x - a| ≤ 1) (F : ℤ → WithBot ℝ)
    (lab : ℤ → Option Bool) : gvLab m a F lab x = lab x := by
  rw [abs_le] at hx
  cases m
  · rfl
  · change PriceSample.launchLab a F lab x = lab x
    unfold PriceSample.launchLab
    rw [ite_eq_right (by omega)]

lemma jUp_finite (m : Bool) (hF : {z : ℤ | F z ≠ ⊥}.Finite) :
    {z : ℤ | jUp m a F z ≠ ⊥}.Finite := by
  refine (hF.union (Set.finite_Icc (a - 1) (a + 1))).subset fun z hz => ?_
  by_cases h : |z - a| ≤ 1
  · rw [abs_le] at h
    exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl (by simpa only [mem_ofPred_eq, jUp_far m h F] using hz)

/-- The jump at one site is at most the continuation scores next to it. -/
lemma jump_arr (m : Bool) (hF : {z : ℤ | F z ≠ ⊥}.Finite)
    (hH : ∀ y, H y ≠ ⊥) (h0 : ∀ y, 0 ≤ WithBot.unbotD 0 (H y)) :
    |WithBot.unbotD 0 (kBotJ m a F H lab) - WithBot.unbotD 0 (gvBot m a F H lab)| ≤
      2 * (1 + win H a) := by
  have hP := shiftArr_support_finite hF lab
  have h1 : |WithBot.unbotD 0 (kBotJ m a F H lab) -
      WithBot.unbotD 0 (gSup (PriceSample.shiftArr F lab) H)| ≤ 1 + win H a := by
    refine gSup_abs (jUp_finite m hP) hP hH h0 (fun y => ?_) fun y => Or.inl (le_jUp m a y _)
    by_cases hy : |y - a| ≤ 1
    · exact Or.inr ⟨hy.trans (by norm_num), jUp_le m a y _⟩
    · exact Or.inl (jUp_far m hy _).le
  have h2 : |WithBot.unbotD 0 (gvBot m a F H lab) -
      WithBot.unbotD 0 (gSup (PriceSample.shiftArr F lab) H)| ≤ 1 + win H a := by
    rw [gvBot_eq]
    refine gSup_abs (shiftArr_support_finite (jUp_finite m hF) _) hP hH h0
      (shift_near (fun x hx => ⟨jUp_far m hx F, gvLab_far m hx F lab⟩) fun x => jUp_le m a x F)
      (shift_near (fun x hx => ⟨(jUp_far m hx F).symm, (gvLab_far m hx F lab).symm⟩)
        fun x => ⟨x, (le_jUp m a x F).trans (le_add_one _)⟩)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

section Clocks
variable {n : Counts} {b : Bits} {r hor : Time} (l : Ordered.Offers) (bp : ℝ)

/-- The list sites and the singleton site. -/
def refs (l : Ordered.Offers) : Finset ℤ := insert l.j (Finset.univ.image l.site)

/-- Every site of the cone box is reached from a reference site. -/
lemma mem_bxG {n : Counts} {hor : Time} {l : Ordered.Offers} {a : ℤ} (h : a ∈ bxG n hor l) :
    ∃ s ∈ refs l, |a - s| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℤ) + 2 := by
  have hW : ∀ y ∈ winBoxAll n hor l, ∃ s ∈ refs l,
      |y - s| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℤ) := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h1
    · obtain ⟨k, _, h2⟩ := Finset.mem_biUnion.1 h1
      refine ⟨l.site k,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩
      rw [Finset.mem_Icc] at h2
      unfold siteBoxRad at h2
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    · refine ⟨l.j, Finset.mem_insert_self _ _, ?_⟩
      rw [winBoxJ, Finset.mem_Icc] at h1
      unfold siteBoxRad at h1
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hG : ∀ y ∈ gConeBox n hor l, ∃ s ∈ refs l,
      |y - s| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℤ) + 1 := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h1
    · obtain ⟨s, hs, h2⟩ := hW y h1
      exact ⟨s, hs, by linarith⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨s, hs, h2⟩ := hW z hz
      refine ⟨s, hs, ?_⟩
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
  rcases Finset.mem_union.1 h with h1 | h1
  · obtain ⟨s, hs, h2⟩ := hG a h1
    exact ⟨s, hs, by linarith⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨s, hs, h2⟩ := hG z hz
    refine ⟨s, hs, ?_⟩
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]

/-- Off the cone box a launch changes neither maximum. -/
lemma jump_off (hn : good n) (hr : r ≤ hor) (m : Bool) {a : ℤ} (ha : a ∉ bxG n hor l) :
    jumpAt n b r hor l bp m a = 0 := by
  have h1 : a ∉ gConeBox n hor l := fun h => ha (Finset.mem_union_left _ h)
  have h2 : a + 1 ∉ gConeBox n hor l := fun h => ha (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨a + 1, h, by ring⟩))
  have f1 := fArr_eq_bot_of_not_mem_gConeBox' (b := b) hn hr l bp h1
  have f2 := fArr_eq_bot_of_not_mem_gConeBox' (b := b) hn hr l bp h2
  unfold jumpAt
  rw [kBotJ_eq_gSup_of_P_bot (shiftArr_fArr_eq_bot_of_not_mem f1 f2),
    gvBot_eq_gSup_of_f_bot f1, sub_self]

lemma jump_le (hn : good n) (he : exactDepth n) (hr : r ≤ hor) (m : Bool) (a : ℤ) :
    |jumpAt n b r hor l bp m a| ≤
      2 * (1 + ∑ i ∈ Finset.Icc (-2 : ℤ) 2, l0Val n b hor (a + i)) := by
  have hF : {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥}.Finite :=
    (gConeBox n hor l).finite_toSet.subset fun z hz => by
      by_contra h
      exact hz (fArr_eq_bot_of_not_mem_gConeBox' hn hr l bp h)
  refine (jump_arr m hF (fun y => ?_) fun y => (hMax_unbot_bounds hn he hr y).1).trans ?_
  · rw [hMax_eq_sMax]
    exact sMax_ne_bot_of_good hn y
  · have h : win (PriceSample.hMax n b r) a ≤
        ∑ i ∈ Finset.Icc (-2 : ℤ) 2, l0Val n b hor (a + i) :=
      Finset.sum_le_sum fun i _ => (hMax_unbot_bounds hn he hr (a + i)).2
    linarith

end Clocks

section Mean
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}

/-- The exponential of the search depth at one site. -/
def ex (N : Ω → Counts) (hor : Time) (x : ℤ) (ω : Ω) : ℝ :=
  Real.exp (8 * (scoreDepth (N ω) x (initialWindow hor) .output : ℝ))

/-- Integrable majorant of the jump at `a`, seen from the reference site `s`. -/
def maj (N : Ω → Counts) (hor : Time) (a s : ℤ) (ω : Ω) : ℝ :=
  Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) *
    (12 * ex N hor s ω + 2 * ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ex N hor (a + i) ω)

lemma ex_mul {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n) (hor : Time) (s x : ℤ) :
    Real.exp (4 * (scoreDepth n s (initialWindow hor) .output : ℝ)) * l0Val n b hor x ≤
      Real.exp (8 * (scoreDepth n s (initialWindow hor) .output : ℝ)) +
        Real.exp (8 * (scoreDepth n x (initialWindow hor) .output : ℝ)) := by
  have h1 := score_bound (b := marks b) (z := x) (w := initialWindow hor) (side := .output)
    (u := 0) hn he
  simp only [abs_zero, add_zero, mul_one] at h1
  set p : ℝ := (scoreDepth n s (initialWindow hor) .output : ℝ)
  set q : ℝ := (scoreDepth n x (initialWindow hor) .output : ℝ)
  have h2 : l0Val n b hor x ≤ Real.exp (4 * q) := by
    unfold l0Val
    linarith [Real.add_one_le_exp (4 * q)]
  have e1 : Real.exp (8 * p) = Real.exp (4 * p) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (8 * q) = Real.exp (4 * q) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (4 * p)).le
  nlinarith [sq_nonneg (Real.exp (4 * p) - Real.exp (4 * q)), sq_nonneg (Real.exp (4 * p)),
    sq_nonneg (Real.exp (4 * q))]

omit [MeasurableSpace Ω] in
lemma maj_nonneg (hor : Time) (a s : ℤ) (ω : Ω) : 0 ≤ maj N hor a s ω := by
  unfold maj ex
  positivity

omit [MeasurableSpace Ω] in
/-- The jump at every site is below the sum of its majorants. -/
lemma jump_maj {ω : Ω} (hn : good (N ω)) (he : exactDepth (N ω)) {r hor : Time} (hr : r ≤ hor)
    (l : Ordered.Offers) (bp : ℝ) (m : Bool) (a : ℤ) :
    |jumpAt (N ω) (B ω) r hor l bp m a| ≤ ∑ s ∈ refs l, maj N hor a s ω := by
  have h0 : ∀ s ∈ refs l, 0 ≤ maj N hor a s ω := fun s _ => maj_nonneg hor a s ω
  by_cases ha : a ∈ bxG (N ω) hor l
  · obtain ⟨s, hs, hd⟩ := mem_bxG ha
    refine le_trans ?_ (Finset.single_le_sum h0 hs)
    refine (jump_le l bp hn he hr m a).trans ?_
    have hd' : |(a : ℝ) - (s : ℝ)| ≤
        4 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) + 2 := by exact_mod_cast hd
    set p : ℝ := (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) with hp
    have hp0 : 0 ≤ p := Nat.cast_nonneg _
    have hone : 1 ≤ Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) * Real.exp (4 * p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hsum : Real.exp (4 * p) *
        (1 + ∑ i ∈ Finset.Icc (-2 : ℤ) 2, l0Val (N ω) (B ω) hor (a + i)) ≤
        6 * ex N hor s ω + ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ex N hor (a + i) ω := by
      rw [mul_add, mul_one, Finset.mul_sum]
      have h1 : Real.exp (4 * p) ≤ ex N hor s ω := Real.exp_le_exp.2 (by linarith)
      have h2 : ∑ i ∈ Finset.Icc (-2 : ℤ) 2, Real.exp (4 * p) * l0Val (N ω) (B ω) hor (a + i) ≤
          ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (ex N hor s ω + ex N hor (a + i) ω) :=
        Finset.sum_le_sum fun i _ => ex_mul hn he hor s (a + i)
      rw [Finset.sum_add_distrib, Finset.sum_const] at h2
      have hc : (Finset.Icc (-2 : ℤ) 2).card = 5 := by decide
      rw [hc, nsmul_eq_mul] at h2
      push_cast at h2
      linarith
    have hl : 0 ≤ 1 + ∑ i ∈ Finset.Icc (-2 : ℤ) 2, l0Val (N ω) (B ω) hor (a + i) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => l0Val_nonneg hn he hor (a + i))
    have hc0 : 0 ≤ Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hone hl
    have h4 := mul_le_mul_of_nonneg_left hsum hc0
    unfold maj
    nlinarith [h3, h4]
  · rw [jump_off l bp hn hr m ha, abs_zero]
    exact Finset.sum_nonneg h0

lemma maj_lintegral (hMC : MarkedClocks α P N B) (hor : Time) (a s : ℤ) :
    AEMeasurable (fun ω => ENNReal.ofReal (maj N hor a s ω)) P ∧
      ∫⁻ ω, ENNReal.ofReal (maj N hor a s ω) ∂P ≤
        ENNReal.ofReal (22 * envK hor * Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|)) := by
  have hi : ∀ x, Integrable (ex N hor x) P := fun x => (eps8_bound hMC hor x).1
  have hb : ∀ x, ∫ ω, ex N hor x ω ∂P ≤ envK hor := fun x => (eps8_bound hMC hor x).2.1
  have hs : Integrable (fun ω => ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ex N hor (a + i) ω) P :=
    integrable_finsetSum _ fun i _ => hi (a + i)
  have hI : Integrable (fun ω => 12 * ex N hor s ω +
      2 * ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ex N hor (a + i) ω) P :=
    ((hi s).const_mul 12).add (hs.const_mul 2)
  have hM : Integrable (maj N hor a s) P := hI.const_mul _
  refine ⟨hM.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hM (Eventually.of_forall fun ω => maj_nonneg hor a s ω)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv : ∫ ω, maj N hor a s ω ∂P = Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) *
      (12 * ∫ ω, ex N hor s ω ∂P +
        2 * ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ∫ ω, ex N hor (a + i) ω ∂P) := by
    unfold maj
    rw [integral_const_mul, integral_add ((hi s).const_mul 12) (hs.const_mul 2),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hi (a + i)]
  have hsum : ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ∫ ω, ex N hor (a + i) ω ∂P ≤ 5 * envK hor := by
    refine (Finset.sum_le_sum fun i _ => hb (a + i)).trans_eq ?_
    rw [Finset.sum_const, show (Finset.Icc (-2 : ℤ) 2).card = 5 by decide, nsmul_eq_mul]
    norm_num
  rw [hv]
  have h1 : 12 * ∫ ω, ex N hor s ω ∂P +
      2 * ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ∫ ω, ex N hor (a + i) ω ∂P ≤
      22 * envK hor := by linarith [hb s]
  calc _ ≤ Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) * (22 * envK hor) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end Mean

end JumpMean

/-- The sum over the sites of the absolute jumps has a finite mean, uniformly in the cut,
the price and the mark. -/
theorem jump_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B)
    (hor : Time) (l : Ordered.Offers) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (bp : ℝ) (m : Bool) (r : Time), r ≤ hor →
      ∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal |jumpAt (N ω) (B ω) r hor l bp m a|) ∂P ≤ C := by
  have hq : (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt qpos_lt_one).ne'
  refine ⟨∑ _s ∈ JumpMean.refs l, ENNReal.ofReal (22 * envK hor * Real.exp 2) *
    (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹), ?_, fun bp m r hr => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 hq))
  have hm := fun a s => JumpMean.maj_lintegral hMC hor a s
  have h1 : ∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal |jumpAt (N ω) (B ω) r hor l bp m a|) ∂P ≤
      ∫⁻ ω, (∑ s ∈ JumpMean.refs l, ∑' a : ℤ, ENNReal.ofReal (JumpMean.maj N hor a s ω)) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [search_event hMC.1] with ω hω
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun a => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => JumpMean.maj_nonneg hor a s ω]
    exact ENNReal.ofReal_le_ofReal (JumpMean.jump_maj hω.1 hω.2 hr l bp m a)
  refine h1.trans ?_
  rw [lintegral_finsetSum' _ fun s _ => AEMeasurable.tsum fun a => (hm a s).1]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [lintegral_tsum fun a => (hm a s).1]
  refine (tsum_le_tsum fun a => (hm a s).2).trans (tsum_ofReal_exp_le _ ?_ s)
  have := (Real.exp_pos (Real.exp 8 * (24 * (hor : ℝ)))).le
  unfold envK
  positivity

end TetrominoDeposition.Exchange.PriceIdentity
