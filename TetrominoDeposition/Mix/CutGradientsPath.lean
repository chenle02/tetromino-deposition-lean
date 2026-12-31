/-
Le Chen. Step 1 of `CutGradients`: the comparison of two scores of one
age at sites close to each other, for one sample. Both are compared with the score at the end
of the first w units of a winner. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Reach
public import TetrominoDeposition.Mix.LocalTarget

@[expose] public section

open Set

namespace TetrominoDeposition.Mix.CutGradientsProof

open Graphical (Counts Time regular)

variable {r d : ℝ} {n : Counts} {w : Noise} {a s t A B m : Time} {e : Bool} {x x' y y' z : ℤ}
  {c c' : List ℤ} {q q' : ℝ} {Sc : Time → ℤ → ℝ} {R : ℝ} {Y : Finset ℤ}

lemma route_cast (h : NoiseRoute r n w a e t x c y q) (hq : q = q') :
    NoiseRoute r n w a e t x c y q' := hq ▸ h

/-- A path keeps its moves when the reward of a stay changes. -/
lemma route_change (h : NoiseRoute r n w a e t x c y q) (r' : ℝ) :
    NoiseRoute r' n w a e t x c y (q + (r' - r) * c.count 0) := by
  induction h with
  | stop no => exact route_cast (.stop no) (by simp)
  | @step e t x u i rest y q hu hit last hi _ ih =>
    refine route_cast (.step hu hit last hi ih) ?_
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h0, ite_false, List.count_cons_of_ne h0]
      ring

/-- Paths of any reward join at a cut. -/
lemma route_join (h : NoiseRoute r n w s true t x c z q) (hst : s ≤ t) (has : a ≤ s)
    (h' : NoiseRoute r n w a true s z c' y q') :
    NoiseRoute r n w a true t x (c ++ c') y (q + q') := by
  refine route_cast (route_change ((route_change h 0).join (show before true s t from hst) has
    (route_change h' 0)) r) ?_
  rw [List.count_append]
  push_cast
  ring

/-- The scores of one sample: the largest rewards of the paths down to the age 0. -/
structure Scored (d : ℝ) (n : Counts) (w : Noise) (Sc : Time → ℤ → ℝ) : Prop where
  top : ∀ s x c y q, NoiseRoute d n w 0 true s x c y q → q ≤ Sc s x
  win : ∀ s x, ∃ c y, NoiseRoute d n w 0 true s x c y (Sc s x)

lemma Scored.low (H : Scored d n w Sc) (has : a ≤ s) (h : NoiseRoute d n w a true s x c z q) :
    q + Sc a z ≤ Sc s x := by
  obtain ⟨c', y, h'⟩ := H.win a z
  exact H.top _ _ _ _ _ (route_join h has bot_le h')

/-- The first part of a winner. -/
lemma Scored.first (H : Scored d n w Sc) (has : a ≤ s) (x : ℤ) :
    ∃ c z q, NoiseRoute d n w a true s x c z q ∧ q + Sc a z = Sc s x := by
  obtain ⟨c, y, h⟩ := H.win s x
  obtain ⟨c₁, c₂, z, q₁, q₂, h₁, h₂, -, hq⟩ :=
    ZeroTails.route_split (show (0 : Time) ≤ a from bot_le) h (.inl ⟨rfl, has⟩)
  refine ⟨c₁, z, q₁, h₁, le_antisymm (H.low has h₁) ?_⟩
  rw [hq]
  linarith [H.top _ _ _ _ _ h₂]

/-- On the redraw test a path has reward between -20 R and 50 R. -/
lemma reward_bounds (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hR : RedrawTest R A B Y n w) (hx : x ∈ Y)
    (ht : t ∈ Icc A B) (ha : a ∈ Icc A t) (h : NoiseRoute d n w a true t x c y q) :
    -(20 * R) ≤ q ∧ q ≤ 50 * R := by
  obtain ⟨h1, -, h3⟩ := hR x hx t ht a ha _ _ _ _ (route_change h 0)
  have h4 := abs_le.mp h3
  have h5 : (c.count 0 : ℝ) ≤ c.length := by exact_mod_cast List.count_le_length
  have h6 : 0 ≤ d * (c.count 0 : ℝ) := by positivity
  have h7 : d * (c.count 0 : ℝ) ≤ c.count 0 := mul_le_of_le_one_left (Nat.cast_nonneg _) hd1
  constructor <;> linarith [h4.1, h4.2]

lemma stay (hn : regular n) (d : ℝ) (w : Noise) (a t : Time) (x : ℤ) :
    ∃ c q, NoiseRoute d n w a true t x c x q := by
  obtain ⟨m, q, h⟩ := stay_path hn w a x true t
  exact ⟨_, _, route_change h d⟩

/-- A score is at most the score at the end of a winner from a later age, up to 70 R. -/
lemma Scored.upper (H : Scored d n w Sc) (hn : regular n) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hR : RedrawTest R A B Y n w) (hx : x ∈ Y) (hs : s ∈ Icc A B)
    (h : NoiseRoute d n w A true B x c z q) (hq : q + Sc A z = Sc B x) :
    Sc s x ≤ Sc A z + 70 * R := by
  have hAB := hs.1.trans hs.2
  obtain ⟨c', p, hp⟩ := stay hn d w s B x
  have h1 := (reward_bounds hd0 hd1 hR hx ⟨hAB, le_rfl⟩ hs hp).1
  have h2 := (reward_bounds hd0 hd1 hR hx ⟨hAB, le_rfl⟩ ⟨le_rfl, hAB⟩ h).2
  linarith [H.low hs.2 hp]

/-- A score is at least the score at a site that is reached, up to 20 R. -/
lemma Scored.lower (H : Scored d n w Sc) (hn : regular n) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hR : RedrawTest R A B Y n w) (hx : x ∈ Y) (hs : s ∈ Icc A B) (hm : m ∈ Icc A s)
    (h : NoiseRoute d n w A true m x c z q) : Sc A z - 20 * R ≤ Sc s x := by
  obtain ⟨c', p, hp⟩ := stay hn d w m s x
  have hj := route_join hp hm.2 hm.1 h
  have h1 := (reward_bounds hd0 hd1 hR hx hs ⟨le_rfl, hs.1⟩ hj).1
  linarith [H.low hs.1 hj]

/-- **The comparison for one sample.** Either the test reaches down to the age 0, or from both
sites the end of the winner of the other is reached. -/
theorem Scored.close (H : Scored d n w Sc) (hn : regular n) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hR0 : 0 ≤ R) (hR : RedrawTest R A B Y n w) (hx : x ∈ Y) (hx' : x' ∈ Y) (hs : s ∈ Icc A B)
    (hreach : A = 0 ∨ ∃ m ∈ Icc A s, ∀ c z q, NoiseRoute d n w A true B x c z q →
      q + Sc A z = Sc B x → ∃ c' q', NoiseRoute d n w A true m x' c' z q') :
    Sc s x - Sc s x' ≤ 90 * R := by
  rcases hreach with rfl | ⟨m, hm, hr⟩
  · obtain ⟨c, y, h⟩ := H.win s x
    obtain ⟨c', y', h'⟩ := H.win s x'
    have h1 := (reward_bounds hd0 hd1 hR hx hs ⟨le_rfl, hs.1⟩ h).2
    have h2 := (reward_bounds hd0 hd1 hR hx' hs ⟨le_rfl, hs.1⟩ h').1
    linarith
  · obtain ⟨c, z, q, h, hq⟩ := H.first (hs.1.trans hs.2) x
    obtain ⟨c', q', h'⟩ := hr c z q h hq
    linarith [H.upper hn hd0 hd1 hR hx hs h hq, H.lower hn hd0 hd1 hR hx' hs hm h']

end TetrominoDeposition.Mix.CutGradientsProof
