/-
Le Chen. Copying one window of a second copy keeps unit jumps and no ties. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Simple
public import Mathlib.Order.Monotone.Union

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (RecordZ Tag Horizon)

/-- One channel of `mix`. -/
def cut (a b : ℝ≥0) (f g : ℝ≥0 → ℤ) (t : ℝ≥0) : ℤ :=
  f (min t a) + (g (min t b) - g (min t a)) + (f t - f (min t b))

lemma mix_cut {a b : Horizon} (h : ∀ p, a p ≤ b p) (x y : RecordZ) (p : Tag) :
    mix a b x y p = cut (a p) (b p) (x p) (y p) := funext fun t => mix_apply h x y p t

variable {a b s t : ℝ≥0} {f g : ℝ≥0 → ℤ}

lemma cut_low (h : a ≤ b) (ht : t ≤ a) : cut a b f g t = f t := by
  simp [cut, min_eq_left ht, min_eq_left (ht.trans h)]

lemma cut_mid (h1 : a ≤ t) (h2 : t ≤ b) : cut a b f g t = f a + (g t - g a) := by
  simp [cut, min_eq_right h1, min_eq_left h2]

lemma cut_high (h : a ≤ b) (ht : b ≤ t) : cut a b f g t = f a + (g b - g a) + (f t - f b) := by
  simp [cut, min_eq_right ht, min_eq_right (h.trans ht)]

lemma cut_mono (h : a ≤ b) (hf : Monotone f) (hg : Monotone g) : Monotone (cut a b f g) := by
  have h1 : MonotoneOn (cut a b f g) (Iic a) := fun s hs t ht hst => by
    rw [cut_low h hs, cut_low h ht]; exact hf hst
  have h2 : MonotoneOn (cut a b f g) (Icc a b) := fun s hs t ht hst => by
    rw [cut_mid hs.1 hs.2, cut_mid ht.1 ht.2]; linarith [hg hst]
  have h3 : MonotoneOn (cut a b f g) (Ici b) := fun s hs t ht hst => by
    rw [cut_high h hs, cut_high h ht]; linarith [hf hst]
  have h4 : MonotoneOn (cut a b f g) (Iic b) := by
    rw [← Iic_union_Icc_eq_Iic h]
    exact h1.union_right h2 isGreatest_Iic (isLeast_Icc h)
  rw [← monotoneOn_univ, ← Iic_union_Ici (a := b)]
  exact h4.union_right h3 isGreatest_Iic isLeast_Ici

lemma Channel.cut (h : a ≤ b) (hf : Channel f) (hg : Channel g) : Channel (cut a b f g) := by
  refine ⟨by rw [cut_low h zero_le, hf.zero], cut_mono h hf.mono hg.mono, fun t => ?_,
    fun t ht => ?_⟩
  · rcases lt_or_ge t a with h1 | h1
    · filter_upwards [hf.right t, Ioo_mem_nhdsGT h1] with s hs hm
      rw [cut_low h hm.2.le, cut_low h h1.le, hs]
    rcases lt_or_ge t b with h2 | h2
    · filter_upwards [hg.right t, Ioo_mem_nhdsGT h2] with s hs hm
      rw [cut_mid (h1.trans hm.1.le) hm.2.le, cut_mid h1 h2.le, hs]
    · filter_upwards [hf.right t, self_mem_nhdsWithin] with s hs hm
      rw [cut_high h (h2.trans (le_of_lt hm)), cut_high h h2, hs]
  · rcases le_or_gt t a with h1 | h1
    · filter_upwards [hf.left t ht, self_mem_nhdsWithin] with s hs hm
      rw [cut_low h ((le_of_lt hm).trans h1), cut_low h h1]
      exact hs
    rcases le_or_gt t b with h2 | h2
    · filter_upwards [hg.left t ht, Ioo_mem_nhdsLT h1] with s hs hm
      rw [cut_mid hm.1.le (hm.2.le.trans h2), cut_mid h1.le h2]
      omega
    · filter_upwards [hf.left t ht, Ioo_mem_nhdsLT h2] with s hs hm
      rw [cut_high h hm.1.le, cut_high h h2.le]
      omega

/-- A launch of the mixed channel is one of the second copy in the window and
one of the first outside it. -/
lemma cut_jump (h : a ≤ b) (hf : Monotone f) (hg : Monotone g) (ht : 0 < t) :
    (∀ s < t, cut a b f g s < cut a b f g t) ↔
      if a < t ∧ t ≤ b then ∀ s < t, g s < g t else ∀ s < t, f s < f t := by
  have hm := cut_mono h hf hg
  split_ifs with hw
  · refine jump_congr hm hg hw.1 fun s h1 h2 => ?_
    rw [cut_mid hw.1.le hw.2, cut_mid h1 (h2.le.trans hw.2)]
    ring
  rcases le_or_gt t a with h1 | h1
  · refine jump_congr hm hf ht fun s _ h2 => ?_
    rw [cut_low h h1, cut_low h (h2.le.trans h1)]
  · have h3 : b < t := lt_of_not_ge fun h2 => hw ⟨h1, h2⟩
    refine jump_congr hm hf h3 fun s h1 h2 => ?_
    rw [cut_high h h3.le, cut_high h h1]
    ring

variable {A B : Horizon} {x y : RecordZ}

lemma mix_jump (h : ∀ p, A p ≤ B p) (hx : Simple x) (hy : Simple y) (p : Tag) (t : ℝ≥0) :
    Jump (mix A B x y) p t ↔ if A p < t ∧ t ≤ B p then Jump y p t else Jump x p t := by
  unfold Jump
  rw [mix_cut h, and_congr_right fun ht => cut_jump (h p) (hx.channel p).mono (hy.channel p).mono ht]
  split_ifs <;> rfl

/-- Two copies without a common launch time can be mixed. -/
theorem Simple.mix (h : ∀ p, A p ≤ B p) (hx : Simple x) (hy : Simple y)
    (hd : ∀ p q t, Jump x p t → ¬ Jump y q t) : Simple (mix A B x y) := by
  refine ⟨fun p => mix_cut h x y p ▸ (hx.channel p).cut (h p) (hy.channel p),
    fun p q t hp hq => ?_, fun p T => ?_⟩
  · rw [mix_jump h hx hy] at hp hq
    split_ifs at hp hq
    · exact hy.apart p q t hp hq
    · exact absurd hp (hd q p t hq)
    · exact absurd hq (hd p q t hp)
    · exact hx.apart p q t hp hq
  · refine ((hx.finite p T).union (hy.finite p T)).subset ?_
    rintro t ⟨hT, hj⟩
    rw [mix_jump h hx hy] at hj
    split_ifs at hj
    · exact .inr ⟨hT, hj⟩
    · exact .inl ⟨hT, hj⟩

lemma not_jump_zero (p : Tag) (t : ℝ≥0) : ¬ Jump 0 p t := fun h => by simpa using h.2 0 h.1

lemma simple_zero : Simple 0 where
  channel _ := ⟨rfl, monotone_const, fun _ => by simp, fun _ _ => by simp⟩
  apart p _ t h _ := absurd h (not_jump_zero p t)
  finite p T := Set.finite_empty.subset fun t ht => not_jump_zero p t ht.2

/-- Keep only the launches in the window. -/
def thin (A B : Horizon) (y : RecordZ) : RecordZ := mix A B 0 y

lemma thin_simple (h : ∀ p, A p ≤ B p) (hy : Simple y) : Simple (thin A B y) :=
  simple_zero.mix h hy fun p _ t hp => absurd hp (not_jump_zero p t)

lemma thin_jump (h : ∀ p, A p ≤ B p) (hy : Simple y) (p : Tag) (t : ℝ≥0) :
    Jump (thin A B y) p t ↔ (A p < t ∧ t ≤ B p) ∧ Jump y p t := by
  rw [thin, mix_jump h simple_zero hy]
  split_ifs with hw <;> simp [hw, not_jump_zero]

lemma thin_apply (h : ∀ p, A p ≤ B p) (y : RecordZ) (p : Tag) (t : ℝ≥0) :
    thin A B y p t = y p (min t (B p)) - y p (min t (A p)) := by
  simp [thin, mix_apply h]

end TetrominoDeposition.Shells.Fresh
