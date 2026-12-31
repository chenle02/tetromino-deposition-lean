/-
Le Chen. Adding the window bounds of L:rc-four over m successive windows: the shortfall δmB
for full paths, the penalty with allowance MmB, and the returns with cost K₀mB, by cutting at
the window ends. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.Transfer
public import TetrominoDeposition.Ring.Exterior.Windows

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover Crossing Returns

variable {M : ℕ}

/-- A trace on two consecutive pieces: the later piece is read first. -/
lemma trace_split {u w : List (Letter M)} {x y q : ℤ} {V : Set ℤ}
    (h : traceRing (u ++ w) x y q V) :
    ∃ (z q₁ q₂ : ℤ) (U W : Set ℤ), traceRing w x z q₂ U ∧ traceRing u z y q₁ W ∧
      q = q₁ + q₂ := by
  obtain ⟨zs, hw, rfl⟩ := h
  rw [List.reverse_append, Ring.walk_append_iff] at hw
  obtain ⟨z, l, e, a, d, h1, h2, rfl, rfl⟩ := hw
  exact ⟨z, a, d, _, _, ⟨l, h1, rfl⟩, ⟨e, h2, rfl⟩, rfl⟩

variable (d : Time → List (Letter M)) (hd : ∀ s t, s ≤ t → d s <+: d t) (hd0 : d 0 = [])
  (h : Time)

include hd hd0 in
/-- Full paths over the first m' windows. -/
lemma full_windows (H : ℝ) (m : ℕ)
    (hwin : ∀ k < m, fullPaths d (tm h k) (tm h (k+1)) H) :
    ∀ m' ≤ m, ∀ (x y q : ℤ) (V : Set ℤ), traceRing (d (tm h m')) x y q V → (q : ℝ) ≤ m' * H := by
  intro m'
  induction m' with
  | zero =>
    intro _ x y q V ht
    simp only [tm, Nat.cast_zero, zero_mul, hd0] at ht
    obtain ⟨-, rfl, -⟩ := trace_nil.mp ht
    simp
  | succ k ih =>
    intro hk x y q V ht
    obtain ⟨u, hu⟩ := hd (tm h k) (tm h (k+1)) (tm_mono h (Nat.le_succ k))
    have hdrop : (d (tm h (k+1))).drop (d (tm h k)).length = u := by
      rw [← hu, List.drop_left' rfl]
    rw [← hu] at ht
    obtain ⟨z, q₁, q₂, U, W, h2, h1, rfl⟩ := trace_split ht
    have b2 := hwin k (by omega) x z q₂ U (by rw [hdrop]; exact h2)
    have b1 := ih (by omega) z y q₁ W h1
    push_cast
    linarith

include hd hd0 in
/-- The penalty between any two cuts in the first m' windows, with allowance m'E. -/
lemma bound_windows (v c E : ℝ) (hc : 0 ≤ c) (hE : 0 ≤ E) (m : ℕ)
    (hwin : ∀ k < m, allCuts d (tm h k) (tm h (k+1))
      (fun a₁ a₂ x y q => Box.bound v c E a₁ a₂ x y q)) :
    ∀ m' ≤ m, ∀ a b : Time, a ≤ b → b ≤ tm h m' → ∀ i j : ℕ, i ≤ j → cut d a i → cut d b j →
      ∀ (x y q : ℤ) (V : Set ℤ), traceRing (((d b).take j).drop i) x y q V →
        Box.bound v c (m' * E) a b x y q := by
  intro m'
  induction m' with
  | zero =>
    intro _ a b hab hb i j hij hi hj x y q V ht
    have hb0 : b = 0 := le_antisymm (by simpa [tm] using hb) bot_le
    have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) bot_le
    subst hb0 ha0
    rw [hd0] at ht
    simp only [List.take_nil, List.drop_nil] at ht
    obtain ⟨rfl, rfl, -⟩ := trace_nil.mp ht
    simp [Box.bound]
  | succ k ih =>
    intro hk a b hab hb i j hij hi hj x y q V ht
    have hmono : Box.bound v c (k * E) a b x y q → Box.bound v c ((k+1 : ℕ) * E) a b x y q := by
      unfold Box.bound
      push_cast
      intro h'
      linarith
    by_cases hbk : b ≤ tm h k
    · exact hmono (ih (by omega) a b hab hbk i j hij hi hj x y q V ht)
    have hbk' : tm h k < b := lt_of_not_ge hbk
    have hw := hwin k (by omega)
    by_cases hak : a ≤ tm h k
    · set t := tm h k
      set l := (d t).length
      have hct : cut d t l := ⟨le_rfl, fun r' hr' => (hd r' t hr'.le).length_le⟩
      have hil : i ≤ l := hi.1.trans (hd a t hak).length_le
      have hlj : l ≤ j := hj.2 t hbk'
      have hdt := hd t b hbk'.le
      have hsplit := piece_split (d b) hil hlj hdt.length_le
      have htake : (d b).take l = (d t).take l := by
        rw [List.take_length, ← List.prefix_iff_eq_take.mp hdt]
      rw [hsplit, htake] at ht
      obtain ⟨z, q₁, q₂, U, W, h2, h1, rfl⟩ := trace_split ht
      have b2 := hw t b le_rfl hbk'.le hb l j le_rfl hlj hct hj x z q₂ U h2
      have b1 := ih (by omega) a t hak le_rfl i l hil hi hct z y q₁ W h1
      unfold Box.bound at b1 b2 ⊢
      have tri := mul_le_mul_of_nonneg_left (abs_sub_le (x:ℝ) z y) hc
      push_cast at b1 b2 ⊢
      nlinarith
    · have hak' : tm h k < a := lt_of_not_ge hak
      have b0 := hw a b hak'.le hab hb i j (hi.2 _ hak') hij hi hj x y q V ht
      unfold Box.bound at b0 ⊢
      push_cast
      have : (0:ℝ) ≤ k * E := mul_nonneg (Nat.cast_nonneg k) hE
      linarith

include hd hd0 in
/-- Returns at z between any two cuts in the first m' windows, with cost m'F. -/
lemma returns_windows (z : ℤ) (Q : Set ℤ) (hz : z ∈ Q) (v F : ℝ) (hF : 0 ≤ F) (m : ℕ)
    (hwin : ∀ k < m, ∃ J ⊆ Q, Returns.onWord (tm h k) (tm h (k+1)) z J v F d) :
    ∀ m' ≤ m, ∀ a b : Time, a ≤ b → b ≤ tm h m' → ∀ i j : ℕ, i ≤ j → cut d a i → cut d b j →
      ∃ (q : ℤ) (V : Set ℤ), V ⊆ Q ∧ v * ((b : ℝ) - a) - m' * F ≤ q ∧
        traceRing (((d b).take j).drop i) z z q V := by
  intro m'
  induction m' with
  | zero =>
    intro _ a b hab hb i j hij hi hj
    have hb0 : b = 0 := le_antisymm (by simpa [tm] using hb) bot_le
    have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) bot_le
    subst hb0 ha0
    rw [hd0]
    refine ⟨0, {z}, singleton_subset_iff.mpr hz, by simp, ?_⟩
    simp only [List.take_nil, List.drop_nil]
    exact trace_nil.mpr ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro hk a b hab hb i j hij hi hj
    have hkF : (0:ℝ) ≤ k * F := mul_nonneg (Nat.cast_nonneg k) hF
    by_cases hbk : b ≤ tm h k
    · obtain ⟨q, V, hV, hq, ht⟩ := ih (by omega) a b hab hbk i j hij hi hj
      refine ⟨q, V, hV, ?_, ht⟩
      push_cast
      linarith
    have hbk' : tm h k < b := lt_of_not_ge hbk
    obtain ⟨J, hJ, hw⟩ := hwin k (by omega)
    by_cases hak : a ≤ tm h k
    · set t := tm h k
      set l := (d t).length
      have hct : cut d t l := ⟨le_rfl, fun r' hr' => (hd r' t hr'.le).length_le⟩
      have hil : i ≤ l := hi.1.trans (hd a t hak).length_le
      have hlj : l ≤ j := hj.2 t hbk'
      have hdt := hd t b hbk'.le
      have hsplit := piece_split (d b) hil hlj hdt.length_le
      have htake : (d b).take l = (d t).take l := by
        rw [List.take_length, ← List.prefix_iff_eq_take.mp hdt]
      obtain ⟨q₂, V₂, hV₂, hq₂, h2⟩ :=
        hw t b le_rfl hbk'.le hb l j le_rfl hlj hct hj z (mem_singleton z) z (mem_singleton z)
      obtain ⟨q₁, V₁, hV₁, hq₁, h1⟩ := ih (by omega) a t hak le_rfl i l hil hi hct
      refine ⟨q₁ + q₂, V₂ ∪ V₁, union_subset (hV₂.trans hJ) hV₁, ?_, ?_⟩
      · push_cast
        linarith
      · rw [hsplit, htake]
        exact trace_concat h2 h1
    · have hak' : tm h k < a := lt_of_not_ge hak
      obtain ⟨q, V, hV, hq, ht⟩ := hw a b hak'.le hab hb i j (hi.2 _ hak') hij hi hj z
        (mem_singleton z) z (mem_singleton z)
      refine ⟨q, V, hV.trans hJ, ?_, ht⟩
      push_cast
      linarith

end TetrominoDeposition.Ring.Exterior
