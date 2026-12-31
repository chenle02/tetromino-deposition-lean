/-
Le Chen. Off three tail events no path that leaves the interval can win. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksExit
public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Cell.RealMaximum
public import TetrominoDeposition.Cell.ReachExchange
public import TetrominoDeposition.Cell.JoinRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame

variable {n : Counts} {b : Bits} {s u i : Time} {x y z q : ℤ}

lemma height_max (hn : good n) (b : Bits) (s : Time) (y : ℤ) :
    IsGreatest (Endgame.offer 0 '' routes n (marks b) 0 s y) (Endgame.height n b s y 0) :=
  profile_max hn 0

/-- The reward up to time u is at most the flat height at any later time. -/
lemma weight_le_height (hn : good n) (hui : u ≤ i) (hq : q ∈ weightsAt n (marks b) 0 u x z) :
    (q:ℝ) ≤ Endgame.height n b i z 0 := by
  obtain ⟨cs, h⟩ := hq
  have hs := passage_stay (b := marks b) (y := z) hn hui
  obtain ⟨d, hd, hg⟩ := optimal_weight (b := marks b) hn hui (stay_reaches hn b hui z)
  rw [hd] at hs
  have hd0 : 0 ≤ d := by exact_mod_cast hs
  obtain ⟨l, hl⟩ := hg
  have hj := join_route (zero_le (a := u)) hui hl h
  have h1 := (height_max hn b i z).2 ⟨(l ++ cs, x, q + d), hj, rfl⟩
  have h2 : (q:ℝ) + d ≤ Endgame.height n b i z 0 := by
    simpa [Endgame.offer] using h1
  have h3 : (0:ℝ) ≤ d := by exact_mod_cast hd0
  linarith

/-- The confined height lies between zero and the height. -/
lemma limited_bounds (hn : good n) (b : Bits) (s : Time) (y : ℤ) (r : ℝ) :
    0 ≤ limited .path y r n b s 0 ∧ limited .path y r n b s 0 ≤ Endgame.height n b s y 0 := by
  have hm := height_max hn b s y
  have h0 : 0 ≤ Endgame.height n b s y 0 := by
    have := weight_le_height (x := y) (z := y) hn (zero_le (a := s))
      ⟨[], .stop (b := marks b) fun v hv => (not_lt.mpr hv.2 hv.1).elim⟩
    simpa using this
  refine ⟨Real.sSup_nonneg ?_, Real.sSup_le ?_ h0⟩
  · rintro _ ⟨⟨cs, x, q⟩, hp, rfl⟩
    have h1 := route_value (b := b) hp.1
    have h2 : q = cs.count 0 := congrArg (fun p => p.2.2) h1
    simp [Endgame.offer, h2]
  · rintro _ ⟨p, hp, rfl⟩
    exact hm.2 ⟨p, hp.1, rfl⟩

/-- Off the penalty event, with the heights at y ± (r + 1) not too large at
integer times and the height at y not too small, confinement costs nothing. -/
lemma confined_wins (hn : good n) {S r : ℕ} {v β K : ℝ}
    (h1 : ∀ j : ℕ, j ≤ S → ∀ z : ℤ, |z - y| = r + 1 →
      Endgame.height n b ((j:ℕ):Time) z 0 ≤ j * v + K * β)
    (h2 : ∀ u : Time, u ≤ (S:Time) → ∀ x q : ℤ, q ∈ weightsAt n (marks b) u (S:Time) x y →
      (q:ℝ) - ((S:ℝ) - u) * v + |(x:ℝ) - y| / (2 * β) ≤ K * β)
    (h3 : S * v - K * β ≤ Endgame.height n b (S:Time) y 0)
    (hr : 3 * (K * β) + |v| < ((r:ℝ) + 1) / (2 * β)) :
    Endgame.height n b (S:Time) y 0 = limited .path y r n b (S:Time) 0 := by
  refine le_antisymm ?_ (limited_bounds hn b _ y r).2
  have hm := height_max hn b (S:Time) y
  obtain ⟨⟨cs, x, q⟩, hp, he⟩ := hm.1
  have hbd : BddAbove (Endgame.offer 0 ''
      {p ∈ routes n (marks b) 0 (S:Time) y | Within .path y r p}) :=
    ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hm.2 ⟨p, hp.1, rfl⟩⟩
  by_cases hw : Within .path y r (cs, x, q)
  · rw [← he]
    exact le_csSup hbd ⟨_, ⟨hp, hw⟩, rfl⟩
  · exfalso
    obtain ⟨u, z, k, k', hu, hz, hk, hk', rfl⟩ := exit_split hn.1 hp hw
    have hu' : (u:ℝ) ≤ S := by exact_mod_cast hu
    have hj : ⌈(u:ℝ)⌉₊ ≤ S := Nat.ceil_le.mpr hu'
    have c1 : (u:ℝ) ≤ ⌈(u:ℝ)⌉₊ := Nat.le_ceil _
    have c2 : (⌈(u:ℝ)⌉₊:ℝ) < u + 1 := Nat.ceil_lt_add_one u.2
    have e1 := weight_le_height (i := ((⌈(u:ℝ)⌉₊ : ℕ) : Time)) hn
      (by exact_mod_cast c1) hk'
    have e2 := h1 _ hj z hz
    have e3 := h2 u hu z k hk
    have hz' : |(z:ℝ) - y| = r + 1 := by exact_mod_cast hz
    rw [hz'] at e3
    have e4 : Endgame.height n b (S:Time) y 0 = (k:ℝ) + k' := by
      rw [← he]; simp [Endgame.offer]
    have e5 : ((⌈(u:ℝ)⌉₊:ℝ) - u) * v ≤ |v| := by
      calc _ ≤ |((⌈(u:ℝ)⌉₊:ℝ) - u) * v| := le_abs_self _
        _ = |(⌈(u:ℝ)⌉₊:ℝ) - u| * |v| := abs_mul _ _
        _ ≤ 1 * |v| := by
          gcongr
          rw [abs_le]; constructor <;> linarith
        _ = |v| := one_mul _
    nlinarith

end TetrominoDeposition.Cell.SquareBlocksProof
