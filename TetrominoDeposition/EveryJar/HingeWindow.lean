/-
Le Chen. T:line-variance (c), second part: the heights read in a window of sites
increase with the window and reach those of the line, and in every large box each threshold of
the ordinary searches is inside. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.HingeWords
public import TetrominoDeposition.Cell.DropLetters

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar

open Graphical LineVariance

variable {n : Counts} {b : Marks} {t : Time} {P Q R : JarBoard} {w w' : List JarLetter}

/-! ### Monotone searches -/

lemma jarBest_mono (g : Mark) (h : P ≤ Q) (a : ℤ) (J : Finset ℤ) :
    jarBest g P a J ≤ jarBest g Q a J :=
  Finset.sup_mono_fun fun j _ => add_le_add_left (h (a + j)) _

lemma jarSpread_mono (g : Mark) (h : P ≤ Q) (a : ℤ) : jarSpread g P a ≤ jarSpread g Q a := by
  intro y
  refine max_le_max (h y) ?_
  unfold jarOffer
  split_ifs
  · exact add_le_add_left (jarBest_mono g h a _) _
  · exact le_rfl

lemma search_sublist (s : w.Sublist w') (h : P ≤ Q) : jarSearch P w ≤ jarSearch Q w' := by
  induction s generalizing P Q with
  | slnil => exact h
  | cons z _ ih => exact ih (h.trans fun _ => le_max_left _ _)
  | cons_cons z _ ih => exact ih (jarSpread_mono z.2 h z.1)

/-- The sites reached from a union are reached from one of the parts. -/
lemma search_split (h : ∀ x, P x ≠ ⊥ → Q x ≠ ⊥ ∨ R x ≠ ⊥) (w : List JarLetter) (x : ℤ) :
    jarSearch P w x ≠ ⊥ → jarSearch Q w x ≠ ⊥ ∨ jarSearch R w x ≠ ⊥ := by
  induction w generalizing P Q R with
  | nil => exact h x
  | cons z w ih =>
    refine ih fun y hy => ?_
    have keep (S : JarBoard) (hs : S y ≠ ⊥) : jarSpread z.2 S z.1 y ≠ ⊥ :=
      ne_bot_of_le_ne_bot hs (le_max_left _ _)
    by_cases hp : P y = ⊥
    swap
    · exact (h y hp).imp (keep Q) (keep R)
    have ho : jarOffer z.2 P z.1 y ≠ ⊥ := by
      intro e
      exact hy (by change max (P y) (jarOffer z.2 P z.1 y) = ⊥; rw [hp, e, max_self])
    have hr : y - z.1 ∈ readers z.2 := by
      by_contra hn
      exact ho (ite_eq_right hn)
    have hd : jarDepart z.2 P z.1 ≠ ⊥ := by
      intro e
      exact ho (by rw [jarOffer, ite_eq_left hr, e, WithBot.bot_add])
    obtain ⟨j, hj, ej⟩ := jarBest_attained hd
    have hs : P (z.1 + j) ≠ ⊥ := by
      intro e
      rw [e, WithBot.bot_add] at ej
      exact hd ej.symm
    have go (S : JarBoard) (hs : S (z.1 + j) ≠ ⊥) : jarSpread z.2 S z.1 y ≠ ⊥ := by
      have hb : jarDepart z.2 S z.1 ≠ ⊥ :=
        ne_bot_of_le_ne_bot (WithBot.add_ne_bot.2 ⟨hs, WithBot.coe_ne_bot⟩) (le_jarBest hj)
      refine ne_bot_of_le_ne_bot (b := jarOffer z.2 S z.1 y) ?_ (le_max_right _ _)
      rw [jarOffer, ite_eq_left hr]
      exact WithBot.add_ne_bot.2 ⟨hb, WithBot.coe_ne_bot⟩
    exact (h _ hs).imp (go Q) (go R)

/-! ### Windows -/

/-- The first clause of C8's word law: the segment lists the launches of the box. -/
def JarBoxReads : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (n : Counts), regular n → ∀ (b : Marks) (t : Time),
    JarReads d (d + L) n b t ((jarSegment d L n b t).map (jarLocate d))

lemma reads_sublist {a c a' c' : ℤ} (h : JarReads a c n b t w) (h' : JarReads a' c' n b t w')
    (ha : a' ≤ a) (hc : c ≤ c') : w.Sublist w' := by
  obtain ⟨J, hJ, rfl⟩ := h
  obtain ⟨K, hK, rfl⟩ := h'
  let f := fun z : Key => decide (z.1 ∈ Finset.Ico a c)
  have hr : Cell.Competition.schedule n (Finset.Ico a c) 0 t (K.filter f) := by
    refine ⟨fun z => ?_, hK.2.filter f⟩
    simp only [List.mem_filter, hK.1, f, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.Ico_subset_Ico ha hc h.1, h.2⟩, h.1⟩⟩
  rw [hJ.unique hr]
  exact List.filter_sublist.map _

lemma windows_grow {lo hi : ℕ → ℤ} (hl : ∀ q : ℕ, lo q ≤ -q) (hh : ∀ q : ℕ, (q : ℤ) < hi q) :
    Tendsto (fun q => Finset.Ico (lo q) (hi q)) atTop atTop := by
  refine tendsto_atTop.2 fun Λ => ?_
  have : ∀ᶠ q : ℕ in atTop, ∀ x ∈ Λ, x ∈ Finset.Ico (lo q) (hi q) :=
    (eventually_all_finset Λ).2 fun x _ => by
      filter_upwards [eventually_ge_atTop x.natAbs] with q hq
      have := hl q
      have := hh q
      rw [Finset.mem_Ico]
      omega
  exact this.mono fun q hq => hq

/-- The word of a wide window exists, and its search from one site reads the passage weights. -/
lemma wide_window (word : JarBoxReads) (race : WordSearch) (hn : good n) (b : Marks) (t : Time)
    (a c x y : ℤ) : ∃ (a' c' : ℤ) (v : List JarLetter), a' ≤ a ∧ c ≤ c' ∧
      JarReads a' c' n b t v ∧ jarSearch (jarPoint y 0) v x = Cell.passage n b 0 t x y := by
  have g := (windows_grow (lo := fun q => -q) (hi := fun q => (-q : ℤ) + (2 * q + 2 : ℕ))
    (fun _ => le_rfl) (fun q => by push_cast; omega)).eventually (race n hn b 0 t bot_le x y)
  obtain ⟨q, hq, h⟩ := ((eventually_ge_atTop (a.natAbs + c.natAbs)).and g).exists
  obtain ⟨J, hJ, e⟩ := word (-q : ℤ) (2 * q + 2) n hn.1 b t
  exact ⟨_, _, _, by omega, by push_cast; omega, ⟨J, hJ, rfl⟩, h J hJ⟩

/-- A window never reads more than the line. -/
lemma window_le (word : JarBoxReads) (race : WordSearch) (hn : good n) (path : HeightPaths n b)
    {a c : ℤ} (h : JarReads a c n b t w) (y : ℤ) : jarWordHeight w y ≤ lineHeight n b t y := by
  obtain ⟨x, hx⟩ := (point_greatest w y).1
  obtain ⟨a', c', v, ha, hc, hv, e⟩ := wide_window word race hn b t a c x y
  have m := search_sublist (P := jarPoint y 0) (reads_sublist h hv ha hc) le_rfl x
  rw [hx, e] at m
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_le_ne_bot WithBot.coe_ne_bot m)
  rw [← hr] at m
  exact_mod_cast (WithBot.coe_le_coe.1 m).trans ((path.greatest t y).2 ⟨x, hr.symm⟩)

/-- Large windows read the height of the line. -/
lemma window_height (word : JarBoxReads) (race : WordSearch) (hn : good n)
    (path : HeightPaths n b) {lo hi : ℕ → ℤ} (hl : ∀ q : ℕ, lo q ≤ -q)
    (hh : ∀ q : ℕ, (q : ℤ) < hi q) (y : ℤ) : ∀ᶠ q in atTop, ∀ v, JarReads (lo q) (hi q) n b t v →
      jarWordHeight v y = lineHeight n b t y := by
  obtain ⟨x, hx⟩ := (path.greatest t y).1
  filter_upwards [(windows_grow hl hh).eventually (race n hn b 0 t bot_le x y)] with q hq v hv
  refine le_antisymm (window_le word race hn path hv y) ?_
  obtain ⟨J, hJ, rfl⟩ := hv
  have e := hq J hJ
  have u := (point_greatest (jarLetters b J) y).2 ⟨x, rfl⟩
  rw [e, hx] at u
  exact_mod_cast WithBot.coe_le_coe.1 u

/-- All sites reached in all windows lie in one finite set. -/
lemma reach_bounded (word : JarBoxReads) (race : WordSearch) (hn : good n) (b : Marks)
    (t : Time) (d p : ℤ) : ∃ M : ℕ, ∀ (a c : ℤ) (v : List JarLetter), JarReads a c n b t v →
      ∀ x, jarSearch (jarStart d p) v x ≠ ⊥ → |x| ≤ M := by
  have fin := (Cell.starts_finite (b := b) (y := 0) hn (bot_le : (0 : Time) ≤ t)).union
    (Cell.starts_finite (b := b) (y := d) hn (bot_le : (0 : Time) ≤ t))
  obtain ⟨M, hM⟩ := (fin.image fun x : ℤ => x.natAbs).bddAbove
  refine ⟨M, fun a c v hv x hx => ?_⟩
  have start (x : ℤ) (h : jarStart d p x ≠ ⊥) : jarPoint 0 0 x ≠ ⊥ ∨ jarPoint d 0 x ≠ ⊥ := by
    by_cases h0 : x = 0
    · subst h0; exact .inl (by rw [jarPoint_self]; exact WithBot.coe_ne_bot)
    by_cases h1 : x = d
    · subst h1; exact .inr (by rw [jarPoint_self]; exact WithBot.coe_ne_bot)
    · exact absurd (by rw [jarStart, jarPoint_ne 0 h0, jarPoint_ne p h1, max_self]) h
  have one (y : ℤ) (h : jarSearch (jarPoint y 0) v x ≠ ⊥) : Cell.passage n b 0 t x y ≠ ⊥ := by
    obtain ⟨a', c', v', ha, hc, hv', e⟩ := wide_window word race hn b t a c x y
    rw [← e]
    exact ne_bot_of_le_ne_bot h (search_sublist (reads_sublist hv hv' ha hc) le_rfl x)
  have m : x.natAbs ≤ M := hM ⟨x, (search_split start v x hx).imp (one 0) (one d), rfl⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast m

/-! ### The cut stays near the reached sites -/

lemma read_le (s : JarState) (z : JarLaunch) : s.1 ≤ (jarRead s z).1 := by
  obtain ⟨_ | a, g⟩ := z
  · exact le_rfl
  · exact fun _ => le_max_left _ _

lemma reads_le (s : JarState) (w : List JarLaunch) : s.1 ≤ (w.foldl jarRead s).1 := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons z w ih => exact (read_le s z).trans (ih _)

lemma reads_search (s : JarState) (w : List JarLaunch) :
    (w.foldl jarRead s).1 = jarSearch s.1 (jarOrdinary w) := by
  induction w generalizing s with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨_ | a, g⟩ := z
    · exact ih s
    · exact ih _

lemma next_cut_bound {g : Mark} {k a : ℤ} {M : ℕ} (hk : |k| ≤ M + 1)
    (h : ∀ x, jarSpread g P a x ≠ ⊥ → |x| ≤ M) : |jarNextCut g P k a| ≤ M + 1 := by
  classical
  have taker (y : ℤ) (hy : y ∈ jarTakers g P a) : |y| ≤ M := by
    unfold jarTakers at hy
    exact h y (ne_bot_of_le_ne_bot (Finset.mem_filter.1 hy).2.1 (le_max_right _ _))
  unfold jarNextCut
  split_ifs
  · rcases Finset.mem_insert.1 (Finset.max'_mem _ (Finset.insert_nonempty k (jarTakers g P a)))
      with e | e
    · rwa [e]
    · exact (taker _ e).trans (by omega)
  · rcases Finset.mem_insert.1 (Finset.min'_mem _ (Finset.insert_nonempty k
      ((jarTakers g P a).image fun y => y - 1))) with e | e
    · rwa [e]
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 e
      rw [← e]
      have := abs_le.1 (taker y hy)
      exact abs_le.2 ⟨by omega, by omega⟩

lemma cut_bound {M : ℕ} (w : List JarLaunch) (s : JarState) (hs : |s.2| ≤ M + 1)
    (h : ∀ x, (w.foldl jarRead s).1 x ≠ ⊥ → |x| ≤ M) : |(w.foldl jarRead s).2| ≤ M + 1 := by
  induction w generalizing s with
  | nil => exact hs
  | cons z w ih =>
    refine ih _ ?_ h
    have now (x : ℤ) (hx : (jarRead s z).1 x ≠ ⊥) : |x| ≤ M :=
      h x (ne_bot_of_le_ne_bot hx (reads_le (jarRead s z) w x))
    obtain ⟨_ | a, g⟩ := z
    · exact hs
    · exact next_cut_bound hs now

lemma inside_of_bound {M : ℕ} {a : ℤ} {L : ℕ} (w : List JarLaunch) (s : JarState)
    (hs : |s.2| ≤ M + 1) (h : ∀ x, jarSearch s.1 (jarOrdinary w) x ≠ ⊥ → |x| ≤ M)
    (ha : a ≤ -(M + 4)) (hL : (M : ℤ) + 3 ≤ a + L) : JarInside a L s w := by
  intro u z v e
  have hu : |(u.foldl jarRead s).2| ≤ M + 1 := by
    refine cut_bound u s hs fun x hx => h x ?_
    rw [← reads_search, e, List.foldl_append]
    exact ne_bot_of_le_ne_bot hx (reads_le _ _ x)
  have r := ((jar_cut_choice z.2 (u.foldl jarRead s).2).1 (u.foldl jarRead s).1)
  have hw := (jar_offsets z.2).2.1
  have := abs_le.1 hu
  constructor <;> omega

end TetrominoDeposition.EveryJar
