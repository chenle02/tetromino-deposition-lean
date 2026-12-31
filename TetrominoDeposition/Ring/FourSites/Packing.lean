/-
Le Chen. Few centres meet the neighbourhood of a site: centres W/4 apart modulo L, within κW
of a site modulo L, number at most 8κ + 1. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Centres
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.FourSites

/-- Points W/4 apart modulo L, all within κW of x modulo L, are at most
⌊8κ⌋ + 1 in number. -/
lemma packing {cs S : Finset ℤ} {L : ℕ} {W κ : ℝ} (hW : 0 < W) (x : ℤ)
    (hsep : ∀ z ∈ cs, ∀ z' ∈ cs, z ≠ z' → ∀ k : ℤ, W/4 ≤ |((z - z' - k*L : ℤ) : ℝ)|)
    (hS : S ⊆ cs) (hnear : ∀ z ∈ S, ∃ k : ℤ, |((z - x - k*L : ℤ) : ℝ)| ≤ κ * W) :
    S.card ≤ ⌊8*κ⌋₊ + 1 := by
  classical
  choose! k hk using hnear
  have hW4 : 0 < W/4 := by positivity
  let d : ℤ → ℝ := fun z => ((z - x - k z * L : ℤ) : ℝ)
  let a : ℤ → ℝ := fun z => (d z + κ * W) / (W/4)
  let f : ℤ → ℕ := fun z => ⌊a z⌋₊
  have ha0 : ∀ z ∈ S, 0 ≤ a z := fun z hz =>
    div_nonneg (by linarith [(abs_le.mp (hk z hz)).1]) hW4.le
  have hmul : ∀ z, a z * (W/4) = d z + κ * W := fun z => div_mul_cancel₀ _ hW4.ne'
  have hmap : MapsTo f S (Finset.range (⌊8*κ⌋₊ + 1)) := by
    intro z hz
    simp only [Finset.coe_range, mem_Iio]
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_iff₀ hW4]
    have := (abs_le.mp (hk z hz)).2
    change d z + κ * W ≤ 8 * κ * (W/4)
    linarith
  have hinj : InjOn f S := by
    intro z hz z' hz' he
    by_contra hne
    have h1 := hsep z (hS hz) z' (hS hz') hne (k z - k z')
    have e : ((z - z' - (k z - k z')*L : ℤ) : ℝ) = d z - d z' := by
      simp only [d]
      push_cast
      ring
    rw [e] at h1
    have h2 : a z < f z + 1 := Nat.lt_floor_add_one (a z)
    have h3 : (f z' : ℝ) ≤ a z' := Nat.floor_le (ha0 z' hz')
    have h4 : a z' < f z' + 1 := Nat.lt_floor_add_one (a z')
    have h5 : (f z : ℝ) ≤ a z := Nat.floor_le (ha0 z hz)
    have he' : (f z : ℝ) = f z' := by exact_mod_cast he
    have h6 : (a z - a z') * (W/4) < 1 * (W/4) :=
      mul_lt_mul_of_pos_right (by linarith) hW4
    have h7 : (a z' - a z) * (W/4) < 1 * (W/4) :=
      mul_lt_mul_of_pos_right (by linarith) hW4
    have h8 : |d z - d z'| < W/4 := by
      rw [abs_lt]
      constructor
      · nlinarith [hmul z, hmul z']
      · nlinarith [hmul z, hmul z']
    linarith
  have := Finset.card_le_card_of_injOn f hmap hinj
  simpa using this

end TetrominoDeposition.Ring.FourSites
