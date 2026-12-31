/-
Le Chen. T:sh-order. The two losses read from the rows, as costs of confinement.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Split
public import TetrominoDeposition.Endgame.TripleReaderSites

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame

variable {ρ v a : ℝ} {n : Counts} {s t : Time} {i y : ℤ} {r : ℕ} {X : Profile ℝ}

lemma row_coe (h : best ρ n full s t i y = ↑a) :
    rowAt ρ v id s t y n i = (true, a - ((t : ℝ) - s) * v) := by
  change (match best ρ n full s t i y with
    | ⊥ => (false, 0)
    | (q : ℝ) => (true, q - ((t : ℝ) - s) * v)) = _
  rw [h]

lemma row_bot (h : best ρ n full s t i y = ⊥) : rowAt ρ v id s t y n i = (false, 0) := by
  change (match best ρ n full s t i y with
    | ⊥ => (false, 0)
    | (q : ℝ) => (true, q - ((t : ℝ) - s) * v)) = _
  rw [h]

/-- The best offer of a row within the radius r of zero, with the centering restored, is the
value of a reward into y. -/
lemma offer_attain (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hst : s ≤ t) {y : ℤ}
    (hy : y ∈ Gaussian.radius r) (X : Profile ℝ) :
    ∃ i ∈ Gaussian.radius r, ∃ q : ℝ, best ρ n full s t i y = ↑q ∧
      Offers.best r (rowAt ρ v id s t y n) X + ((t : ℝ) - s) * v = X i + q := by
  have hs : (Offers.sites r (rowAt ρ v id s t y n)).Nonempty := by
    obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot (by simp) (best_self (b := full) (y := y) hρ hn hst))
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, by rw [row_coe hq.symm]⟩⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs fun i => X i + (rowAt ρ v id s t y n i).2
  obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hi
  have hb : best ρ n full s t i y ≠ ⊥ := fun h => by simp [row_bot h] at hf
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp hb
  refine ⟨i, hr, q, hq.symm, ?_⟩
  rw [Offers.best, dite_eq_left hs, Gaussian.offered, he, row_coe hq.symm]
  ring

lemma offer_le (hi : i ∈ Gaussian.radius r) (h : best ρ n full s t i y = ↑a) (X : Profile ℝ) :
    X i + a ≤ Offers.best r (rowAt ρ v id s t y n) X + ((t : ℝ) - s) * v := by
  have hs : i ∈ Offers.sites r (rowAt ρ v id s t y n) :=
    Finset.mem_filter.mpr ⟨hi, by rw [row_coe h]⟩
  rw [Offers.best, dite_eq_left (show (Offers.sites r _).Nonempty from ⟨i, hs⟩),
    Gaussian.offered]
  have hu := Finset.le_sup' (fun j => X j + (rowAt ρ v id s t y n j).2) hs
  simp only [row_coe h] at hu
  linarith only [hu]

/-- With all times cut at zero the best offer is the maximum over the inputs in the box. -/
lemma start_value (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (s : Time) (r : ℕ) (X : Profile ℝ) :
    boxed ρ .start 0 r n full s X =
      Offers.best r (rowAt ρ v id 0 s 0 n) X + ((s : ℝ) - (0 : Time)) * v := by
  refine (((slabPaths.2.1 ρ hρ n hn full X s 0 r r.cast_nonneg).1 .start).1).unique ?_
  constructor
  · obtain ⟨i, hi, q, hq, he⟩ :=
      offer_attain (v := v) hρ hn (bot_le : (0 : Time) ≤ s) (Offers.zero_in r) X
    obtain ⟨cs, hc⟩ := ((best_coe hn bot_le).mp hq).1
    exact ⟨cs, i, q, hc, Triple.Incoming.in_radius.mp hi, he⟩
  · rintro _ ⟨cs, i, q, hc, hi, rfl⟩
    obtain ⟨a, ha, hq⟩ := Gains.move_best hρ hn bot_le hc
    exact (add_le_add_right hq _).trans (offer_le (Triple.Incoming.in_radius.mpr hi) ha X)

/-- The second row on the first profile lies between the confined and the free maximum. -/
lemma middle_bounds (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hst : s ≤ t) (r : ℕ)
    (X : Profile ℝ) :
    let H := run ρ n full 0 X s
    let V := Offers.best r (rowAt ρ v id s t 0 n) (fun i => H i - H 0) +
      ((t : ℝ) - s) * v + H 0
    boxed ρ .path 0 r n full t X ≤ V ∧ V ≤ run ρ n full 0 X t 0 := by
  intro H V
  constructor
  · obtain ⟨cs, x, q, hc, hb, he⟩ :=
      ((slabPaths.2.1 ρ hρ n hn full X t 0 r r.cast_nonneg).1 .path).1.1
    obtain ⟨z, l, e, a, d, hl, hf, hs, hq⟩ := (split_moves (show 0 ≤ s from bot_le) hst).1 hc
    obtain ⟨k, hk⟩ := hl.1
    have hz : z = 0 + l.sum := congrArg (fun p : Trail => p.2.1) (route_value hk)
    have hr : z ∈ Gaussian.radius r := Triple.Incoming.in_radius.mpr (hz ▸ hb l e hs)
    obtain ⟨d', hd, hle⟩ := Gains.move_best hρ hn hst hl
    obtain ⟨a', ha, hle'⟩ := Gains.move_best hρ hn bot_le hf
    have h₁ : X x + a' ≤ H z := Gains.run_ge hρ hn ha X
    have h₂ := offer_le (v := v) hr hd fun i => H i - H 0
    rw [he, hq]
    linarith only [h₁, h₂, hle, hle']
  · obtain ⟨j, _, d, hd, he⟩ := offer_attain (v := v) hρ hn hst (Offers.zero_in r)
      fun i => H i - H 0
    obtain ⟨x, a, ha, hx⟩ := Gains.run_win hρ hn s j X
    have h := join_le (ρ := ρ) (b := full) (x := x) (z := j) (y := 0) hn
      (show 0 ≤ s from bot_le) hst
    rw [ha, hd, ← WithBot.coe_add] at h
    obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot h)
    rw [← hc, WithBot.coe_le_coe] at h
    have hu := Gains.run_ge hρ hn hc.symm X
    change H j = X x + a at hx
    unfold V
    linarith only [he, hx, hu, h]

lemma fresh_cost (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (m r : ℕ) (w : Pair) (hn : good w.2)
    (hp : w.1 0 = 0) :
    Triple.readFresh r (slabFresh ρ v id m w) .loss = lossAt ρ id .start m 0 r w := by
  have h := start_value (v := v) hρ hn m r w.1
  simp only [Triple.readFresh, slabFresh, lossAt, gainAt, Gains.gain_eq, hp, id] at h ⊢
  rw [h, NNReal.coe_zero]
  ring

lemma middle_cost (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (m r : ℕ) (w : Pair) (hn : good w.2)
    (hp : w.1 0 = 0) :
    0 ≤ Triple.readMiddle r (slabMiddle ρ v id m w) .loss ∧
      Triple.readMiddle r (slabMiddle ρ v id m w) .loss ≤
        lossAt ρ id .path (2 * (m : Time)) 0 r w := by
  have hm : (m : Time) ≤ 2 * (m : Time) := by rw [two_mul]; exact le_add_self
  obtain ⟨hl, hu⟩ := middle_bounds (v := v) hρ hn hm r w.1
  have e : Triple.profile (slabMiddle ρ v id m w) =
      fun i => run ρ w.2 full 0 w.1 m i - run ρ w.2 full 0 w.1 m 0 := by
    funext i
    simp only [Triple.profile, slabMiddle, gainAt, Gains.gain_eq, hp, id]
    ring
  simp only [Triple.readMiddle, e]
  simp only [slabMiddle, lossAt, gainAt, Gains.gain_eq, hp, id]
  push_cast at hl hu ⊢
  constructor <;> linarith only [hl, hu]

end TetrominoDeposition.Sh.Twin
