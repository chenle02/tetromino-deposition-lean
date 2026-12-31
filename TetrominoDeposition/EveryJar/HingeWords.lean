/-
Le Chen. T:line-variance (c), first part: on every finite word the largest backward
score is the largest final height, and the gain of the enlarged searches is never negative.
Proof of `JarWordGain` from `RaceImage`. Book, Chapter 13 (E:jar-max, L:jar-gap, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.HingeTarget
public import TetrominoDeposition.EveryJar.Cut
public import TetrominoDeposition.Graphical.Row

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.EveryJar

open Graphical LineVariance

variable {g : Mark} {P Q : JarBoard} {a y : ℤ} {h h' : Profile ℕ}

/-- The heights after one launch. -/
def jarPut (z : JarLetter) (h : Profile ℕ) : Profile ℕ := fun y =>
  if y - z.1 ∈ footprint z.2 then raise z.2 (y - z.1) (shift z.1 h) else h y

lemma height_cons (z : JarLetter) (w : List JarLetter) :
    jarWordHeight (z :: w) = jarPut z (jarWordHeight w) := rfl

lemma le_jarPut (z : JarLetter) (h : Profile ℕ) : h ≤ jarPut z h := by
  intro y
  unfold jarPut
  split_ifs with hy
  · have := raises_top hy (shift z.1 h)
    simp only [shift, sub_add_cancel] at this
    exact this.le
  · exact le_rfl

lemma jarPut_mono (z : JarLetter) (hh : h ≤ h') : jarPut z h ≤ jarPut z h' := by
  intro y
  unfold jarPut
  split_ifs with hy
  · obtain ⟨c, hc, e⟩ := (raise_max z.2 (y - z.1) (shift z.1 h)).1
    have b := (raise_max z.2 (y - z.1) (shift z.1 h')).2 c hc
    have m : shift z.1 h c ≤ shift z.1 h' c := hh _
    change (raise z.2 (y - z.1) (shift z.1 h) : ℕ) ≤ raise z.2 (y - z.1) (shift z.1 h')
    omega
  · exact hh y

lemma height_sublist {w w' : List JarLetter} (s : w.Sublist w') :
    jarWordHeight w ≤ jarWordHeight w' := by
  induction s with
  | slnil => exact le_rfl
  | cons z _ ih => exact ih.trans (le_jarPut z _)
  | cons_cons z _ ih => exact jarPut_mono z ih

/-! ### Duality of the maximum -/

/-- The score of the backward search plus the height left to earn. -/
def jarPair (P : JarBoard) (h : Profile ℕ) (y : ℤ) : WithBot ℤ := P y + ((h y : ℤ) : WithBot ℤ)

lemma pair_up (y : ℤ) : ∃ y', jarPair (jarSpread g P a) h y ≤ jarPair P (jarPut (a, g) h) y' := by
  have stay : jarPair P h y ≤ jarPair P (jarPut (a, g) h) y := by
    unfold jarPair
    gcongr
    exact_mod_cast le_jarPut (a, g) h y
  rcases max_cases (P y) (jarOffer g P a y) with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨y, by rwa [jarPair, jarSpread, e]⟩
  by_cases hc : y - a ∈ readers g
  swap
  · refine ⟨y, ?_⟩
    rw [jarPair, jarSpread, e, jarOffer, ite_eq_right hc, WithBot.bot_add]
    exact bot_le
  by_cases hd : jarDepart g P a = ⊥
  · refine ⟨y, ?_⟩
    rw [jarPair, jarSpread, e, jarOffer, ite_eq_left hc, hd, WithBot.bot_add, WithBot.bot_add]
    exact bot_le
  obtain ⟨j, hj, ej⟩ := jarBest_attained hd
  refine ⟨a + j, ?_⟩
  have b := (raise_max g j (shift a h)).2 (y - a) hc
  have es : shift a h (y - a) = h y := by rw [shift, sub_add_cancel]
  have ew : weight g j (y - a) = 1 + jarPeak g j - cost g (y - a) := rfl
  have ep : jarPut (a, g) h (a + j) = raise g j (shift a h) := by
    simp only [jarPut, add_sub_cancel_left, ite_eq_left hj]
  rw [es, ew] at b
  rw [jarPair, jarSpread, e, jarOffer, ite_eq_left hc, jarDepart, ← ej, jarPair, ep]
  generalize P (a + j) = v
  induction v using WithBot.recBotCoe with
  | bot => simp only [WithBot.bot_add, le_refl]
  | coe v =>
    simp only [← WithBot.coe_add, WithBot.coe_le_coe]
    omega

lemma pair_down (y : ℤ) :
    ∃ y', jarPair P (jarPut (a, g) h) y ≤ jarPair (jarSpread g P a) h y' := by
  by_cases hy : y - a ∈ footprint g
  swap
  · refine ⟨y, ?_⟩
    simp only [jarPair, jarPut, ite_eq_right hy]
    gcongr
    exact le_max_left _ _
  obtain ⟨c, hc, e⟩ := (raise_max g (y - a) (shift a h)).1
  refine ⟨a + c, ?_⟩
  have es : shift a h c = h (a + c) := by rw [shift, add_comm]
  have ew : weight g (y - a) c = 1 + jarPeak g (y - a) - cost g c := rfl
  have b := le_jarBest (g := g) (P := P) (a := a) hy
  rw [add_sub_cancel] at b
  have o : jarOffer g P a (a + c) ≤ jarSpread g P a (a + c) := le_max_right _ _
  have low : P y + (jarPeak g (y - a) : WithBot ℤ) + ((1 - (cost g c : ℤ) : ℤ) : WithBot ℤ) ≤
      jarSpread g P a (a + c) := by
    refine (add_le_add_left b _).trans (le_of_eq_of_le ?_ o)
    simp only [jarOffer, add_sub_cancel_left, ite_eq_left hc, jarDepart]
  refine le_of_eq_of_le ?_ (add_le_add_left low ((h (a + c) : ℤ) : WithBot ℤ))
  simp only [jarPair, jarPut, ite_eq_left hy, e, es, ew]
  generalize P y = v
  induction v using WithBot.recBotCoe with
  | bot => simp only [WithBot.bot_add]
  | coe v =>
    simp only [← WithBot.coe_add, WithBot.coe_inj]
    omega

lemma greatest_iff {f k : ℤ → WithBot ℤ} (u : ∀ y, ∃ y', f y ≤ k y') (v : ∀ y, ∃ y', k y ≤ f y')
    (m : WithBot ℤ) : IsGreatest (range f) m ↔ IsGreatest (range k) m := by
  have one {f k : ℤ → WithBot ℤ} (u : ∀ y, ∃ y', f y ≤ k y') (v : ∀ y, ∃ y', k y ≤ f y')
      (hm : IsGreatest (range f) m) : IsGreatest (range k) m := by
    have up : m ∈ upperBounds (range k) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨y', hy⟩ := v y
      exact hy.trans (hm.2 ⟨y', rfl⟩)
    obtain ⟨y, hy⟩ := hm.1
    obtain ⟨y', hy'⟩ := u y
    exact ⟨⟨y', le_antisymm (up ⟨y', rfl⟩) (hy ▸ hy')⟩, up⟩
  exact ⟨one u v, one v u⟩

theorem search_greatest (P : JarBoard) (w : List JarLetter) (m : WithBot ℤ) :
    IsGreatest (range (jarSearch P w)) m ↔ IsGreatest (range (jarPair P (jarWordHeight w))) m := by
  induction w generalizing P with
  | nil =>
    have : jarPair P (jarWordHeight []) = P := by
      funext y
      simp [jarPair, jarWordHeight]
    rw [this]
    rfl
  | cons z w ih =>
    rw [height_cons]
    exact (ih (jarSpread z.2 P z.1)).trans (greatest_iff pair_up pair_down m)

lemma jarPoint_self (y v : ℤ) : jarPoint y v y = (v : WithBot ℤ) := ite_eq_left rfl

lemma jarPoint_ne {x y : ℤ} (v : ℤ) (hx : x ≠ y) : jarPoint y v x = ⊥ := ite_eq_right hx

/-- One search: the largest final score is the height at its start. -/
lemma point_greatest (w : List JarLetter) (y : ℤ) :
    IsGreatest (range (jarSearch (jarPoint y 0) w)) ((jarWordHeight w y : ℤ) : WithBot ℤ) := by
  rw [search_greatest]
  constructor
  · exact ⟨y, by rw [jarPair, jarPoint_self]; norm_cast; ring⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = y
    · subst hx
      rw [jarPair, jarPoint_self]
      norm_cast
      omega
    · rw [jarPair, jarPoint_ne 0 hx, WithBot.bot_add]
      exact bot_le

lemma start_pair (h : Profile ℕ) (d p : ℤ) : IsGreatest (range (jarPair (jarStart d p) h))
    ((max (h 0 : ℤ) (h d + p) : ℤ) : WithBot ℤ) := by
  have e (y : ℤ) : jarPair (jarStart d p) h y =
      max (jarPair (jarPoint 0 0) h y) (jarPair (jarPoint d p) h y) := max_add _ _ _
  have low : jarPair (jarPoint 0 0) h 0 = ((h 0 : ℤ) : WithBot ℤ) := by
    rw [jarPair, jarPoint_self]; norm_cast; ring
  have high : jarPair (jarPoint d p) h d = ((h d + p : ℤ) : WithBot ℤ) := by
    rw [jarPair, jarPoint_self]; norm_cast; ring
  have up : ((max (h 0 : ℤ) (h d + p) : ℤ) : WithBot ℤ) ∈
      upperBounds (range (jarPair (jarStart d p) h)) := by
    rintro _ ⟨y, rfl⟩
    rw [e, WithBot.coe_max]
    refine max_le_max ?_ ?_
    · by_cases hy : y = 0
      · subst hy; exact low.le
      · rw [jarPair, jarPoint_ne 0 hy, WithBot.bot_add]; exact bot_le
    · by_cases hy : y = d
      · subst hy; exact high.le
      · rw [jarPair, jarPoint_ne p hy, WithBot.bot_add]; exact bot_le
  refine ⟨?_, up⟩
  rcases max_cases (h 0 : ℤ) (h d + p) with ⟨q, -⟩ | ⟨q, -⟩
  · refine ⟨0, le_antisymm (up ⟨0, rfl⟩) ?_⟩
    rw [q, ← low, e]
    exact le_max_left _ _
  · refine ⟨d, le_antisymm (up ⟨d, rfl⟩) ?_⟩
    rw [q, ← high, e]
    exact le_max_right _ _

theorem top_greatest (d p : ℤ) (w : List JarLetter) :
    IsGreatest (range (jarSearch (jarStart d p) w)) (jarTop d p w : WithBot ℤ) :=
  (search_greatest _ w _).2 (start_pair (jarWordHeight w) d p)

lemma top_sublist (d p : ℤ) {w w' : List JarLetter} (s : w.Sublist w') :
    jarTop d p w ≤ jarTop d p w' := by
  have h0 : jarWordHeight w 0 ≤ jarWordHeight w' 0 := height_sublist s 0
  have hd : jarWordHeight w d ≤ jarWordHeight w' d := height_sublist s d
  unfold jarTop
  omega

/-! ### The sign of the gain -/

lemma line_gain (race : RaceImage) {d : ℤ} (hd : 1 ≤ d) (p : ℤ) (w : List JarLaunch) :
    jarTop d p (jarOrdinary w) ≤ jarTop (d + 1) p (jarLineWord (jarStart d p, 0) w) := by
  obtain ⟨e, image⟩ := race d hd p w
  obtain ⟨x, hx⟩ := (top_greatest d p (jarOrdinary w)).1
  have a := image x
  rw [e, hx] at a
  exact WithBot.coe_le_coe.1 (a.trans ((top_greatest (d + 1) p _).2 ⟨_, rfl⟩))

/-- The word without the launches of the extra clock. -/
def jarStrip (w : List JarLaunch) : List JarLaunch := w.filter fun z => z.1.isSome

lemma ordinary_strip (w : List JarLaunch) : jarOrdinary (jarStrip w) = jarOrdinary w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨_ | a, g⟩ := z
    · simpa [jarStrip, jarOrdinary] using ih
    · simpa [jarStrip, jarOrdinary] using ih

/-- Deleting the extra launches leaves no clipped launch, and the rest of the word is unchanged. -/
lemma strip_sublist (a : ℤ) (L : ℕ) (s : JarState) (w : List JarLaunch) :
    (jarLineWord s (jarStrip w)).Sublist (jarBoxWord a L s w) := by
  induction w generalizing s with
  | nil => exact List.Sublist.slnil
  | cons z w ih =>
    obtain ⟨_ | b, g⟩ := z
    · have e : jarStrip ((none, g) :: w) = jarStrip w := by simp [jarStrip]
      rw [e]
      exact (ih s).cons _
    · have e : jarStrip ((some b, g) :: w) = (some b, g) :: jarStrip w := by simp [jarStrip]
      rw [e]
      exact (ih _).cons_cons _

theorem jar_word_gain (race : RaceImage) : JarWordGain := by
  refine ⟨top_greatest, fun d hd p w => ⟨line_gain race hd p w, fun a L _ => ?_⟩⟩
  have one := line_gain race hd p (jarStrip w)
  rw [ordinary_strip] at one
  exact sub_nonneg.2 (one.trans (top_sublist (d + 1) p (strip_sublist a L _ w)))

end TetrominoDeposition.EveryJar
