/-
Le Chen. Proof of L:power-range-tests on the clocks: the last
step of the dyadic induction. A clock interval of sticky length at most two holds many clock
times, so the unit mesh of the library is replaced by the noise of a path that stays. Book,
Chapter 14, L:power-range-tests, Step 2.
-/
module

public import TetrominoDeposition.Mix.BridgePaths
public import TetrominoDeposition.Cell.LeafPay
public import TetrominoDeposition.Cell.DyadicPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Graphical Cell Cell.Chord

variable {n : Counts} {b : Bits}

lemma stay_count_aux (hn : regular n) (a : Time) (x : ℤ) : ∀ (k : ℕ) (e : Bool) (t : Time),
    Bridge.seen e (n x) t = k → a ≤ t → (e = false → a < t) →
      ∃ l z, Route n (marks b) a x (window e a t) l x z ∧ (k:ℤ) - n x a ≤ z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e t hk hat he
    rcases last_or_none hn (marks b) x (w := window e a t) (t := t)
      (fun v hv => (Bridge.mem_window.mp hv).2.1) with no | ⟨u,i,g,l⟩
    · refine ⟨[],0,.stop no,?_⟩
      rw [← hk, Bridge.seen_same hn hat he fun v hv hr => no v hv (cover_iff.mpr hr), sub_self]
    · have hr := cover_iff.mp l.covers
      have hu := (Bridge.mem_window.mp l.mem).1
      have hlast := Bridge.seen_last hn l.mem fun v hv hg => l.maximal v hv (cover_iff.mpr hg)
      have hj : n x u = leftLim (n x) u + 1 := ((hn x).2.2.2.2 u hr).1
      obtain ⟨cs,z,hz,hz'⟩ := ih (leftLim (n x) u) (by
        rw [← hk, hlast, hj]; exact Nat.lt_succ_self _)
        false u rfl hu.le fun _ => hu
      have hf := l.fire
      have hh := l.hit
      rw [← hf.2] at hh
      have hi : i = x := by simpa [marks, (cell_data _).1, sub_eq_zero, eq_comm] using hh
      subst hi
      obtain ⟨-,hr2,hw⟩ := cell_data (b (i, leftLim (n i) u))
      have h0 : (0:ℤ) ∈ readers g := by
        rw [← hf.2, marks, hr2]; split <;> simp
      have h1 : weight g (i-i) 0 = 1 := by
        rw [← hf.2, sub_self]
        exact (hw 0 (by rw [hr2]; split <;> simp)).trans (by simp)
      refine ⟨0::cs,1+z,?_,?_⟩
      · rw [← h1]
        exact .step l.mem l.fire l.hit l.maximal h0 (by simpa [window] using hz)
      · rw [← hk, hlast, hj]
        push_cast
        linarith

/-- A path that stays collects every mark at its site. -/
lemma stay_count (hn : regular n) {a t : Time} (hat : a ≤ t) (x : ℤ) :
    ∃ k ∈ weightsAt n (marks b) a t x x, (n x t:ℤ) - n x a ≤ k := by
  obtain ⟨l,z,h,hz⟩ := stay_count_aux (b := b) hn a x _ true t rfl hat (by simp)
  exact ⟨z,⟨l,by simpa [window] using h⟩,hz⟩

/-- The same with the S marks alone, centred. -/
lemma stay_plain (hn : regular n) {a t : Time} (hat : a ≤ t) (x : ℤ) {d κ : ℝ} (hd : 0 ≤ d) :
    ∃ k ∈ weightsAt n (marks b) a t x x,
      Bridge.plain d κ n b x t - Bridge.plain d κ n b x a + κ * ((t:ℝ) - a) ≤ d * k := by
  obtain ⟨k,hk,h⟩ := stay_count (b := b) hn hat x
  refine ⟨k,hk,?_⟩
  obtain ⟨h1,h2⟩ := decomposition n hn b
  have hm := ((h2 true).1 x).2.1 hat
  have e1 := h1 x t
  have e2 := h1 x a
  have : (stream false n b x t : ℝ) - stream false n b x a ≤ k := by
    have : (stream false n b x t : ℤ) - stream false n b x a ≤ k := by omega
    exact_mod_cast this
  unfold Bridge.plain
  nlinarith [mul_le_mul_of_nonneg_left this hd]

variable {m : Marks} {v : ℝ → ℝ} {d t s : Time} {ν J Z w e : ℝ}

lemma relative_near (hν : |ν| * s ≤ 2) {l : Time} (hl : l ∈ Icc t (t+s)) {y : ℤ}
    (hy : |relativeSite d ν l y| ≤ Z) : |relativeSite d ν (t+s) y| ≤ Z+2 := by
  have h₁ : (t:ℝ) ≤ l := hl.1
  have h₂ : (l:ℝ) ≤ t+s := by simpa using (show (l:ℝ) ≤ ((t+s:Time):ℝ) from hl.2)
  have h₃ : |ν*((t:ℝ)+s-l)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hν
  rw [show relativeSite d ν (t+s) y = relativeSite d ν l y+ν*((t:ℝ)+s-l)
    by unfold relativeSite; rw [NNReal.coe_add]; ring]
  exact (abs_add_le _ _).trans (add_le_add hy h₃)

/-- The last step of the dyadic induction, when paths that stay are quiet. -/
lemma leaf_quiet (hn : good n) (hx : exactDepth n) (hν : |ν| * s ≤ 2) (he : 0 ≤ e) (hJ : 2 ≤ J)
    (hq : ∀ (x : ℤ) (u l : Time), t ≤ u → u ≤ l → l ≤ t+s → ∃ k ∈ weightsAt n m u l x x,
      ((l:ℝ)-u) * v w - e*(1+|relativeSite d ν (t+s) x|/J) ≤ k)
    (ht : spatialTest n m v d ν J w e t s) : allDistances n m v d ν J w e t s := by
  intro Z hz
  obtain ⟨h₁,h₂⟩ := shifted_cost hJ hz he
  have hp : 0 < J := by linarith
  have near {q : ℝ} (hq : |q| ≤ Z+2) : e*(1+|q|/J) ≤ 2*(e*(1+Z/J)) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hq hp.le) _)
      he).trans h₂
  have hi (u l) (hu : t ≤ u) (hul : u ≤ l) (hl : l ≤ t+s) :
      segmentPay n m v d ν Z w (2048*(e*(1+Z/J))) u l := by
    intro x y k hk hm
    have hx' := relative_near hν ⟨hu,hul.trans hl⟩ (hm _ (first_mem hul hk d ν))
    have hy' := relative_near hν ⟨hu.trans hul,hl⟩ (hm _ (last_mem hul hk d ν))
    obtain ⟨i,hi,hi'⟩ := hq x t u le_rfl hu (hul.trans hl)
    obtain ⟨j,hj,hj'⟩ := hq y l (t+s) (hu.trans hul) hl le_rfl
    have hw := weight_add (hu.trans hul) hl (weight_add hu hul hi hk) hj
    have h₅ := (extended_pay hn hx le_rfl le_self_add le_rfl hw w).trans (ht _ (by linarith) y hy')
    have h₆ : ((t+s:Time):ℝ) = t+s := NNReal.coe_add _ _
    have h₇ := near hx'
    have h₈ := near hy'
    unfold piecePay at h₅ ⊢
    push_cast at h₅ hj'
    nlinarith
  exact ⟨test_whole hn hx hz ht,fun u hu => hi t u le_rfl hu.1 hu.2,
    fun u hu => hi u (t+s) hu.1 hu.2 le_rfl,
    fun u l hu hul hl => (hi u l hu hul hl).raise (by linarith)⟩

end TetrominoDeposition.Mix
