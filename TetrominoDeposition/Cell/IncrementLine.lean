/-
Le Chen. From the box to the line at a fixed cut: the board, the last left site and the
remaining scores of a large box are those of the line. Book, Chapters 13 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementSuffix
public import TetrominoDeposition.Cell.IncrementSupplyTarget
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.ExitLoss

@[expose] public section
noncomputable section

open Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {Z W : Board} {h h' : Profile ℝ} {k i : ℤ} {e : Bool}

/-! ### A board is determined by its values -/

lemma board_le (g : ∀ h, ∃ v, evaluates Z h v ∧ evaluates W h v) {i : ℤ} {z : ℝ}
    (hz : Z i = z) : W i = z := by
  obtain ⟨v₀, a₀, b₀⟩ := g fun _ => 0
  have hz0 : z ≤ v₀ := by
    have := evaluates_le a₀ i
    rw [hz, ← WithBot.coe_add] at this
    simpa using WithBot.coe_le_coe.mp this
  obtain ⟨v, a, b⟩ := g fun j => if j = i then v₀ - z + 1 else 0
  have hv : z + (v₀ - z + 1) ≤ v := by
    have := evaluates_le a i
    simp only [ite_true, hz] at this
    exact WithBot.coe_le_coe.mp (by rw [WithBot.coe_add]; exact this)
  have one : ∀ {Y : Board}, evaluates Y (fun _ => 0) v₀ →
      evaluates Y (fun j => if j = i then v₀ - z + 1 else 0) v →
      Y i + ((v₀ - z + 1 : ℝ) : Value) = v := by
    intro Y y₀ y
    obtain ⟨j, hj⟩ := y.1
    by_cases hji : j = i
    · subst hji; simpa using hj
    · exfalso
      have hj' := evaluates_le y₀ j
      simp only [hji, ite_false] at hj
      rw [hj] at hj'
      have := WithBot.coe_le_coe.mp hj'
      linarith
  have hb := one b₀ b
  have ha := one a₀ a
  rw [hz, ← WithBot.coe_add] at ha
  have ha' := WithBot.coe_injective ha
  rcases hw : W i with _ | w
  · rw [hw] at hb
    change (⊥ : Value) + _ = _ at hb
    rw [WithBot.bot_add] at hb
    exact absurd hb.symm (WithBot.coe_ne_bot)
  · rw [hw] at hb
    change (w : Value) + _ = _ at hb
    rw [← WithBot.coe_add] at hb
    have := WithBot.coe_injective hb
    exact congrArg _ (show w = z by linarith)

lemma board_unique (g : ∀ h, ∃ v, evaluates Z h v ∧ evaluates W h v) : Z = W := by
  funext i
  rcases hz : Z i with _ | z
  · rcases hw : W i with _ | w
    · rfl
    · have := board_le (fun h => (g h).imp fun _ x => ⟨x.2, x.1⟩) hw
      rw [hz] at this
      exact this
  · exact (board_le g hz).symm

/-- The incoming search on the line at price a. -/
def lineBoard (n : Counts) (b : Marks) (s t : Time) (y : ℤ) (a : ℝ) : Board :=
  fun i => IncrementSupply.lift (passage n b s t i y) + (a : Value)

lemma lineBoard_value (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) (a : ℝ) (h : Profile ℝ) :
    evaluates (lineBoard n b s t y a) h (a + flow realStep n b s h t y) := by
  have g := profile_max (s := s) (t := t) (b := b) (y := y) hn h
  have cell : ∀ {x q : ℤ}, passage n b s t x y = q →
      lineBoard n b s t y a x + (h x : Value) = ((a + (h x + (q:ℝ)) : ℝ) : Value) := by
    intro x q hq
    rw [lineBoard, hq]
    change ((q:ℝ) : Value) + (a : Value) + (h x : Value) = _
    rw [← WithBot.coe_add, ← WithBot.coe_add]
    exact congrArg _ (by ring)
  constructor
  · obtain ⟨⟨cs, x, q⟩, hr, he⟩ := g.1
    have hq : q ∈ weightsAt n b s t x y := ⟨cs, hr⟩
    have hne : passage n b s t x y ≠ ⊥ := fun e => by
      have := passage_bot.mp e
      rw [this] at hq
      exact hq
    obtain ⟨q', hp, cs', hr'⟩ := optimal_weight hn hst hne
    have h1 : q ≤ q' := by
      have := best_weight hn hst hq
      rw [hp] at this
      exact WithBot.coe_le_coe.mp this
    have h2 : h x + (q':ℝ) ≤ flow realStep n b s h t y := g.2 ⟨(cs', x, q'), hr', rfl⟩
    have h3 : (q:ℝ) ≤ q' := Int.cast_le.mpr h1
    change h x + (q:ℝ) = flow realStep n b s h t y at he
    refine ⟨x, (cell hp).trans (congrArg _ ?_)⟩
    linarith
  · rintro _ ⟨x, rfl⟩
    by_cases hx : passage n b s t x y = ⊥
    · change IncrementSupply.lift (passage n b s t x y) + (a : Value) + (h x : Value) ≤ _
      rw [hx]
      change (⊥ : Value) + _ + _ ≤ _
      simp
    · obtain ⟨q, hp, cs, hr⟩ := optimal_weight hn hst hx
      change lineBoard n b s t y a x + (h x : Value) ≤ _
      rw [cell hp]
      exact WithBot.coe_le_coe.mpr (add_le_add le_rfl (g.2 ⟨(cs, x, q), hr, rfl⟩))

/-! ### The last left site -/

variable (d : ℤ) (L : ℕ)

/-- Colours at sites not reached by both searches. -/
def Reached (p : Race) : Prop :=
  (∀ j, p.cut < j → j ≤ 0 → p.original.right j ≠ ⊥) ∧
    ∀ j, 0 ≤ j → j ≤ p.cut → p.original.left j ≠ ⊥

lemma spread_reached (Z : Board) (i j : ℤ) (e : Bool) (hz : Z j ≠ ⊥) : spread Z i e j ≠ ⊥ :=
  fun he => hz (le_bot_iff.mp (he ▸ spread_floor Z i j e))

lemma reached_step (p : Race) (ho : Ordered p.original p.cut) (g : Reached p) (z : Launch) :
    Reached (boxSend d L p z) := by
  rcases z with ⟨_ | i, e⟩
  · exact g
  change Reached ⟨act p.original i e, _, nextCut (score p.original) p.cut i e⟩
  obtain ⟨g1, g2⟩ := g
  simp only [Reached, act, nextCut]
  split_ifs with hu hd
  · obtain ⟨he, hi, hk, _⟩ := hu
    refine ⟨fun j hj h0 => spread_reached _ _ _ _ (g1 j (by omega) h0), fun j h0 hj => ?_⟩
    by_cases hjk : j ≤ p.cut
    · exact spread_reached _ _ _ _ (g2 j h0 hjk)
    · have hj' : j = i+1 := by omega
      have hl : p.original.left i ≠ ⊥ := by
        rw [hi]; intro hb
        exact hk (by simp [score, hb, le_bot_iff.mp (hb ▸ ho.1 _ le_rfl)])
      rw [he, at_neighbor _ (Or.inr hj')]
      exact fun hb => hl (le_bot_iff.mp ((le_max_right _ _).trans hb.le))
  · obtain ⟨he, hi, hk⟩ := hd
    refine ⟨fun j hj h0 => ?_, fun j h0 hj => spread_reached _ _ _ _ (g2 j h0 (by omega))⟩
    by_cases hjk : p.cut < j
    · exact spread_reached _ _ _ _ (g1 j hjk h0)
    · have hj' : j = i-1 := by omega
      have hr : p.original.right i ≠ ⊥ := by
        rw [hi]; intro hb
        rcases ho.2 (p.cut+1) (by omega) with hl | hl
        · simp [score, hb, hl] at hk
        · rw [hb] at hl; exact not_lt_bot hl
      rw [he, at_neighbor _ (Or.inl hj')]
      exact fun hb => hr (le_bot_iff.mp ((le_max_right _ _).trans hb.le))
  · exact ⟨fun j hj h0 => spread_reached _ _ _ _ (g1 j hj h0),
      fun j h0 hj => spread_reached _ _ _ _ (g2 j h0 hj)⟩

lemma reached_fold (p : Race) (ha : Aligned p.original p.enlarged p.cut) (g : Reached p)
    (w : List Launch) : Reached (w.foldl (boxSend d L) p) := by
  induction w generalizing p with
  | nil => exact g
  | cons z w ih =>
    exact ih _ (align_box_step d L ha z) (reached_step d L p (dominates_of_aligned p ha).1 g z)

lemma race_reached (y : ℤ) (hy : 1 ≤ y) (b : ℝ) (w : List Launch) :
    let r := w.foldl (boxSend d L) (runPair y 0 b)
    Ordered r.original r.cut ∧ Reached r := by
  refine ⟨(dominates_box hy 0 b d L w).1, reached_fold d L _ (aligned_start y hy _) ⟨?_, ?_⟩ w⟩
  · intro j h1 h2
    change (0:ℤ) < j at h1
    omega
  · intro j h1 h2
    change j ≤ (0:ℤ) at h2
    obtain rfl : j = 0 := by omega
    simp [runPair, beginRace, start]

/-- The left sites are exactly those up to the race's cut. -/
lemma left_sites {p : Race} (ho : Ordered p.original p.cut) (g : Reached p) (j : ℤ) :
    ((∃ v : ℝ, p.original.left j = v ∧ p.original.right j ≤ v) ∨
      (j ≤ 0 ∧ p.original.left j = ⊥ ∧ p.original.right j = ⊥)) ↔ j ≤ p.cut := by
  constructor
  · intro hj
    by_contra hc
    have hc := not_le.mp hc
    rcases hj with ⟨v, hl, hr⟩ | ⟨h0, _, hr⟩
    · rcases ho.2 j hc with hb | hb
      · rw [hb] at hl; exact WithBot.bot_ne_coe hl
      · rw [hl] at hb; exact hb.not_ge hr
    · exact g.1 j hc h0 hr
  · intro hj
    rcases hl : p.original.left j with _ | v
    · refine Or.inr ⟨?_, rfl, le_bot_iff.mp ((ho.1 j hj).trans hl.le)⟩
      by_contra h0
      exact g.2 j (by omega) hj hl
    · exact Or.inl ⟨v, rfl, (ho.1 j hj).trans hl.le⟩

/-! ### Large boxes -/

variable {n : Counts}

lemma ordinary_box (hn : regular n) (B : Bits) (s t : Time) :
    ∃ J, schedule n (Finset.Ico d (d+L-1)) s t J ∧
      keepOrdinary (boxWord d L n B s t) = letters B J := by
  have g := boxSched_spec d L hn s t
  refine ⟨(boxSched d L n s t).filter fun z => decide (z.1 < d+L-1), ⟨fun z => ?_, g.2.filter _⟩, ?_⟩
  · rw [List.mem_filter, g.1 z, decide_eq_true_eq, Finset.mem_Ico, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a.1, c⟩, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨⟨a.1, by omega⟩, b⟩, a.2⟩
  · rw [boxWord]
    induction boxSched d L n s t with
    | nil => rfl
    | cons z J ih =>
      by_cases hz : z.1 < d+L-1
      · simp only [letters, List.map_cons, keepOrdinary, dec, hz, ite_true, List.filterMap_cons,
          Option.map_some, List.filter_cons, decide_true] at ih ⊢
        rw [ih]
      · simp only [letters, List.map_cons, keepOrdinary, dec, hz, ite_false, List.filterMap_cons,
          Option.map_none, List.filter_cons, decide_false, Bool.false_eq_true] at ih ⊢
        exact ih

/-- The race of the box [−q, q+1] on the launches in (s, t]. -/
def boxRace (y : ℤ) (b : ℝ) (q : ℕ) (n : Counts) (B : Bits) (s t : Time) : Race :=
  (boxWord (-q : ℤ) (2*q+2) n B s t).foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 b)

/-- The reward of the original letters of the box on (0, s]. -/
def boxRest (q : ℕ) (n : Counts) (B : Bits) (s : Time) : Profile ℝ :=
  (raw (-q : ℤ) (2*q+2) n B s).foldr readRow flat

open IncrementSupply in
/-- In a large box the race has the board and the cut of the line. -/
lemma race_line (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    ∀ᶠ q : ℕ in atTop, score (boxRace y a q n B s t).original = joint n (marks B) t s y a ∧
      (boxRace y a q n B s t).cut = cut n (marks B) t s y a ∧
      {j | isLeft n (marks B) t s y a j} = Iic (cut n (marks B) t s y a) := by
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 ((eventual_search hn hst 0).and (eventual_search hn hst y))
  filter_upwards [contains_eventually Λ] with q hq
  obtain ⟨J, hJ, hK⟩ := ordinary_box (-q : ℤ) (2*q+2) hn.1 B s t
  obtain ⟨e0, ey⟩ := hΛ _ hq
  have ho : (boxRace y a q n B s t).original =
      ⟨lineBoard n (marks B) s t 0 0, lineBoard n (marks B) s t y a⟩ := by
    rw [boxRace, original_word, hK]
    change applyPair (start y ((a:ℝ) - 0*y)) _ = _
    rw [zero_mul, sub_zero, pair_entries]
    congr 1
    · exact board_unique fun h => ⟨_, e0 J hJ B h 0, lineBoard_value hn hst _ _ _ h⟩
    · exact board_unique fun h => ⟨_, ey J hJ B h a, lineBoard_value hn hst _ _ _ h⟩
  have hl : lineBoard n (marks B) s t 0 0 = left n (marks B) t s := by
    funext j; simp [lineBoard, left]
  have hr : lineBoard n (marks B) s t y a = fun j => right n (marks B) t s y j + ((a:ℝ) : Value) :=
    rfl
  rw [hl, hr] at ho
  refine ⟨by rw [ho]; rfl, ?_⟩
  obtain ⟨g1, g2⟩ := race_reached (-q : ℤ) (2*q+2) y hy a (boxWord (-q : ℤ) (2*q+2) n B s t)
  have hs := left_sites g1 g2
  change ∀ j, ((∃ v : ℝ, (boxRace y a q n B s t).original.left j = v ∧
    (boxRace y a q n B s t).original.right j ≤ v) ∨ (j ≤ 0 ∧
      (boxRace y a q n B s t).original.left j = ⊥ ∧
        (boxRace y a q n B s t).original.right j = ⊥)) ↔ j ≤ (boxRace y a q n B s t).cut at hs
  have hset : {j | isLeft n (marks B) t s y a j} = Iic (boxRace y a q n B s t).cut := by
    ext j
    rw [mem_Iic, ← hs j, ho]
    have hb : right n (marks B) t s y j + ((a:ℝ) : Value) = ⊥ ↔ right n (marks B) t s y j = ⊥ := by
      simp [WithBot.add_eq_bot]
    simp only [hb]
    rfl
  have hc : cut n (marks B) t s y a = (boxRace y a q n B s t).cut := by
    rw [cut, hset, csSup_Iic]
  exact ⟨hc.symm, by rw [hset, hc]⟩

open IncrementSupply in
/-- The left set of the target is a half line, so its supremum is attained. -/
lemma left_half_line (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    IsGreatest {j | isLeft n (marks B) t s y a j} (cut n (marks B) t s y a) := by
  obtain ⟨q, _, _, h⟩ := (race_line hn hst B y hy a).exists
  rw [h]
  exact isGreatest_Iic

lemma rest_line (hn : good n) (B : Bits) (s : Time) (j : ℤ) :
    (∀ q, 0 ≤ boxRest q n B s j ∧ boxRest q n B s j ≤ IncrementSupply.rest n (marks B) s j) ∧
      ∀ᶠ q : ℕ in atTop, boxRest q n B s j = IncrementSupply.rest n (marks B) s j := by
  have hf : flow realStep n (marks B) 0 flat s j = IncrementSupply.rest n (marks B) s j := by
    have := affine_height hn (marks B) s j 0
    rw [flat_eq, zero_mul, sub_zero] at this
    exact this
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨J, hJ, e⟩ := raw_schedule hn.1 (-q : ℤ) (2*q+2) B s
    rw [boxRest, ← e, ← hf]
    exact ⟨subword_row (List.nil_sublist _) flat j, hJ.bounded hn B flat j⟩
  · obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 (eventually_flow hn (s := 0) (t := s) bot_le j)
    filter_upwards [contains_eventually Λ] with q hq
    obtain ⟨J, hJ, e⟩ := raw_schedule hn.1 (-q : ℤ) (2*q+2) B s
    rw [boxRest, ← e, ← hf, hΛ _ ?_ B flat, hJ.flow_eq hn]
    intro i hi
    have h := Finset.mem_Ico.mp (hq hi)
    exact Finset.mem_Ico.mpr (by omega)

/-! ### The term D under a change of the reward -/

lemma worth_congr (hZ : ∀ j, Z j ≠ ⊥ → h j = h' j) : worth Z h = worth Z h' := by
  have : (fun i => Z i + (h i : Value)) = fun i => Z i + (h' i : Value) := by
    funext i
    by_cases hi : Z i = ⊥
    · simp [hi]
    · rw [hZ i hi]
  have he : ∀ v, evaluates Z h v ↔ evaluates Z h' v := fun v => by unfold evaluates; rw [this]
  by_cases g : ∃ v, evaluates Z h v
  · obtain ⟨v, hv⟩ := g
    rw [worth_eq hv, worth_eq ((he v).mp hv)]
  · rw [worth, worth, dite_eq_right_of_eq_false (eq_false g),
      dite_eq_right_of_eq_false (eq_false fun ⟨v, hv⟩ => g ⟨v, (he v).mpr hv⟩)]

lemma spread_support (hZ : {j | Z j ≠ ⊥}.Finite) (i : ℤ) (e : Bool) :
    {j | spread Z i e j ≠ ⊥}.Finite := by
  refine (hZ.union (Set.toFinite {i-1, i, i+1})).subset fun j hj => ?_
  by_cases h : j = i-1 ∨ j = i ∨ j = i+1
  · exact Or.inr (by simpa using h)
  · push Not at h
    rw [mem_ofPred_eq, at_other Z h.2.1 fun _ => ⟨h.1, h.2.2⟩] at hj
    exact Or.inl hj

lemma insert_support (hZ : {j | Z j ≠ ⊥}.Finite) (k : ℤ) :
    {j | insertValue Z k ⊥ j ≠ ⊥}.Finite := by
  refine (hZ.image (imageSite k)).subset fun j hj => ?_
  by_cases hk : j = k+1
  · subst hk; simp at hj
  · obtain ⟨i, rfl⟩ := image_cover k j hk
    rw [mem_ofPred_eq, insert_image] at hj
    exact ⟨i, hj, rfl⟩

/-- For a board of finite support, D only reads finitely many rewards. -/
lemma holeTerm_eventually (hZ : {j | Z j ≠ ⊥}.Finite) (k i : ℤ) (e : Bool) {f : ℕ → Profile ℝ}
    (hf : ∀ j, ∀ᶠ q in atTop, f q j = h j) :
    ∀ᶠ q in atTop, holeTerm Z k i e (f q) = holeTerm Z k i e h := by
  have hT := insert_support (spread_support hZ i e) (nextCut Z k i e)
  filter_upwards [(hT.eventually_all).mpr fun j _ => hf j, hf (nextCut Z k i e + 1)] with q h1 h2
  unfold holeTerm
  rw [h2, worth_congr h1]

/-- D is at most the reward at the vacancy. -/
lemma holeTerm_le (hE : ∀ h' : Profile ℝ, ∃ v, evaluates Z h' v) (h0 : ∀ j, 0 ≤ h j) :
    holeTerm Z k i e h ≤ h k + h (k+1) + h (k+2) := by
  have hs : 0 ≤ h k + h (k+1) + h (k+2) := by linarith [h0 k, h0 (k+1), h0 (k+2)]
  have hg : h (nextCut Z k i e + 1) ≤ h k + h (k+1) + h (k+2) := by
    obtain ⟨c1, c2⟩ := nextCut_range Z k i e
    have : nextCut Z k i e + 1 = k ∨ nextCut Z k i e + 1 = k+1 ∨ nextCut Z k i e + 1 = k+2 := by
      omega
    rcases this with e1 | e1 | e1 <;> rw [e1] <;> linarith [h0 k, h0 (k+1), h0 (k+2)]
  unfold holeTerm
  rcases hq : residual Z k i e with _ | x
  · exact hs
  change max (x + h (nextCut Z k i e + 1) - worth _ h) 0 ≤ _
  refine max_le ?_ hs
  obtain ⟨V, hV⟩ : ∃ V, evaluates (insertValue (spread Z i e) (nextCut Z k i e) ⊥) h V := by
    obtain ⟨v, hv⟩ := hE (readRow (i, e) (fun j => h (imageSite (nextCut Z k i e) j)))
    exact ⟨v, evaluate_insert (evaluate_spread i e hv)⟩
  rw [worth_eq hV]
  have hx : (x : Value) ≤ Z k := by
    have : residual Z k i e ≤ Z k := by
      unfold residual; split
      · exact min_le_left _ _
      · exact bot_le
    rw [hq] at this
    exact this
  have hle := evaluates_le hV (imageSite (nextCut Z k i e) k)
  rw [insert_image] at hle
  have := (add_le_add (hx.trans (spread_floor Z i k e)) le_rfl).trans hle
  rw [← WithBot.coe_add] at this
  linarith [WithBot.coe_le_coe.mp this, h0 (imageSite (nextCut Z k i e) k)]

end Competition

end TetrominoDeposition.Cell
