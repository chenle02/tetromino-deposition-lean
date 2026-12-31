/-
Le Chen. The path of the box word is a best passage. On a window where the search is shallow,
the site at the bottom of the path of the window's word is the start of a passage that attains
the height at the top: one of the pairs (z, q) of `Strayed`. Words of adjacent windows
concatenate, and the path of the whole word passes through the path of each later window.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateMerge
public import TetrominoDeposition.Cell.PowerSegmentStraight

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical Traced

namespace Competition

variable {n : Counts} {B : Bits} {a b u v T : Time} {Λ : Finset ℤ} {J : List Key} {i : ℤ} {K : ℕ}

/-- An earlier base time allows more searches. -/
lemma chain_base {s s' : Time} (h : s' ≤ s) {k : ℕ} :
    ∀ {x : ℤ} {w : Set Time}, chain n s k x w → chain n s' k x w := by
  induction k with
  | zero => intro x w _; trivial
  | succ k ih =>
    intro x w hc
    obtain ⟨t, ht, j, hj, hr, c, hc', hch⟩ := hc
    exact ⟨t, ht, j, hj, hr, c, hc', chain_mono (ih hch) (Ioo_subset_Ioo_left h)⟩

/-- On a window with a shallow search, the bottom of the path of the word is
the start of a passage that attains the value of the word, and it is near. -/
theorem path_start (hn : good n) (hab : a ≤ b) (hJ : schedule n Λ a b J)
    (hΛ : Finset.Icc (i - 4 * K) (i + 4 * K) ⊆ Λ) (hk : ¬ chain n a K i (Ioc a b))
    (g : Profile ℝ) :
    ∃ q : ℤ, passage n (marks B) a b (pathEnd (letters B J) g i) i = (q : WithBot ℤ) ∧
      g (pathEnd (letters B J) g i) + q = (letters B J).foldr readRow g i ∧
      |pathEnd (letters B J) g i - i| ≤ 4 * (K : ℤ) := by
  obtain ⟨z, hz⟩ : ∃ z, z = pathEnd (letters B J) g i := ⟨_, rfl⟩
  rw [← hz]
  let f : Profile ℝ := Function.update g z (g z + 1)
  have e1 := flow_word hn hab B hJ hΛ hk g
  have e2 := flow_word hn hab B hJ hΛ hk f
  have tr := fold_transfer (letters B J) g f i 1 (by rw [← hz]; simp [f])
  obtain ⟨⟨cs, x, q⟩, hmem, hval⟩ :=
    (profile_max (b := marks B) (s := a) (t := b) (y := i) hn f).1
  have hx : x = z := by
    by_contra hne
    have hg := (profile_max (b := marks B) (s := a) (t := b) (y := i) hn g).2
      (mem_image_of_mem (offer g) hmem)
    have e : offer f (cs, x, q) = offer g (cs, x, q) := by simp [offer, f, hne]
    linarith only [hg, e, hval, e1, e2, tr]
  subst hx
  have hw : q ∈ weightsAt n (marks B) a b x i := ⟨cs, hmem⟩
  have le := best_weight hn hab hw
  obtain ⟨q', hq', cs', hcs'⟩ := optimal_weight hn hab (ne_bot_of_le_ne_bot WithBot.coe_ne_bot le)
  have hq'le := (profile_max (b := marks B) (s := a) (t := b) (y := i) hn g).2
    (mem_image_of_mem (offer g) (show (cs', x, q') ∈ routes n (marks B) a b i from hcs'))
  have qq : (q : ℝ) ≤ q' := by
    rw [hq'] at le
    exact_mod_cast WithBot.coe_le_coe.mp le
  have hfz : offer f (cs, x, q) = g x + 1 + q := by simp [offer, f]
  have hgz : offer g (cs', x, q') = g x + q' := rfl
  refine ⟨q', hq', ?_, starts_near hn hab hk hq'⟩
  linarith only [hq'le, qq, hfz, hgz, hval, e1, e2, tr]

variable (d : ℤ) (L : ℕ)

/-- The letters of the box on (a, b], latest first. -/
def wordIn (n : Counts) (B : Bits) (a b : Time) : List Letter :=
  letters B (boxSched d L n a b)

lemma boxTimed_fst (n : Counts) (B : Bits) (a b : Time) :
    (boxTimed d L n B a b).map Prod.fst = wordIn d L n B a b := by
  simp only [boxTimed, wordIn, letters, List.map_map]
  rfl

lemma boxTimed_append (hn : regular n) (B : Bits) (hau : a ≤ u) (hub : u ≤ b) :
    boxTimed d L n B a b = boxTimed d L n B u b ++ boxTimed d L n B a u := by
  have g := boxTimed_spec d L hn B a b
  have g1 := boxTimed_spec d L hn B u b
  have g2 := boxTimed_spec d L hn B a u
  refine timed_same g ⟨?_, ?_⟩ (fun _ _ _ => Iff.rfl)
  · exact List.pairwise_append.mpr ⟨g1.1, g2.1, fun p hp q hq =>
      lt_of_le_of_lt ((g2.2 q).mp hq).2.1.2 ((g1.2 p).mp hp).2.1.1⟩
  · intro q
    rw [List.mem_append, g1.2, g2.2]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, ⟨lt_of_le_of_lt hau h2.1, h2.2⟩, h3⟩
      · exact ⟨h1, ⟨h2.1, h2.2.trans hub⟩, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt q.2 u with c | c
      · exact Or.inr ⟨h1, ⟨h2.1, c⟩, h3⟩
      · exact Or.inl ⟨h1, ⟨c, h2.2⟩, h3⟩

/-- The word of a window is the word of its later part, then of its earlier part. -/
lemma wordIn_append (hn : regular n) (B : Bits) (hau : a ≤ u) (hub : u ≤ b) :
    wordIn d L n B a b = wordIn d L n B u b ++ wordIn d L n B a u := by
  rw [← boxTimed_fst, ← boxTimed_fst, ← boxTimed_fst, boxTimed_append d L hn B hau hub,
    List.map_append]

/-- The height at a site with a shallow search is the value of the box word. -/
lemma height_word (hn : good n) (hΛ : Finset.Icc (i - 4 * K) (i + 4 * K) ⊆ Finset.Ico d (d + L))
    (hk : ¬ chain n 0 K i (Ioc 0 u)) (g : Profile ℝ) :
    flow realStep n (marks B) 0 g u i = (wordIn d L n B 0 u).foldr readRow g i :=
  flow_word hn zero_le B (boxSched_spec d L hn.1 0 u) hΛ hk g

/-- The site at time u of the path of the box word on (0, T] into y, from the
heights g. -/
def site (n : Counts) (B : Bits) (T : Time) (g : Profile ℝ) (y : ℤ) (u : Time) : ℤ :=
  pathEnd (wordIn d L n B u T) ((wordIn d L n B 0 u).foldr readRow g) y

/-- The path passes through its site at a later time. -/
lemma site_step (hn : regular n) (B : Bits) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T) :
    site d L n B T g y a = pathEnd (wordIn d L n B a v) ((wordIn d L n B 0 a).foldr readRow g)
      (site d L n B T g y v) := by
  rw [site, site, wordIn_append d L hn B hav hvT, pathEnd_append,
    wordIn_append d L hn B (zero_le : (0 : Time) ≤ a) hav, List.foldr_append]

/-- Between two times with shallow searches the path follows a passage that
attains the height: the two requirements on (z, q) in `Strayed`. -/
theorem site_passage (hn : good n) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T)
    (hΛv : Finset.Icc (site d L n B T g y v - 4 * K) (site d L n B T g y v + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hΛa : Finset.Icc (site d L n B T g y a - 4 * K) (site d L n B T g y a + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hkv : ¬ chain n 0 K (site d L n B T g y v) (Ioc 0 v))
    (hka : ¬ chain n 0 K (site d L n B T g y a) (Ioc 0 a)) :
    ∃ q : ℤ, passage n (marks B) a v (site d L n B T g y a) (site d L n B T g y v) =
        (q : WithBot ℤ) ∧
      flow realStep n (marks B) 0 g a (site d L n B T g y a) + q =
        flow realStep n (marks B) 0 g v (site d L n B T g y v) := by
  have hkw : ¬ chain n a K (site d L n B T g y v) (Ioc a v) := fun hc =>
    hkv (chain_mono (chain_base zero_le hc) (Ioc_subset_Ioc_left zero_le))
  obtain ⟨q, hq, hval, -⟩ := path_start (B := B) hn hav (boxSched_spec d L hn.1 a v) hΛv hkw
    ((wordIn d L n B 0 a).foldr readRow g)
  refine ⟨q, ?_, ?_⟩
  · rw [site_step d L hn.1 B g y hav hvT]
    exact hq
  · rw [height_word d L hn hΛa hka g, height_word d L hn hΛv hkv g,
      wordIn_append d L hn.1 B (zero_le : (0 : Time) ≤ a) hav, List.foldr_append,
      site_step d L hn.1 B g y hav hvT]
    exact hval

/-- Over a short window with a shallow search the path moves little. -/
theorem site_near (hn : good n) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T)
    (hΛv : Finset.Icc (site d L n B T g y v - 4 * K) (site d L n B T g y v + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hkw : ¬ chain n a K (site d L n B T g y v) (Ioc a v)) :
    |site d L n B T g y a - site d L n B T g y v| ≤ 4 * (K : ℤ) := by
  obtain ⟨q, -, -, near⟩ := path_start (B := B) hn hav (boxSched_spec d L hn.1 a v) hΛv hkw
    ((wordIn d L n B 0 a).foldr readRow g)
  rw [site_step d L hn.1 B g y hav hvT]
  exact near

end Competition

end TetrominoDeposition.Cell
