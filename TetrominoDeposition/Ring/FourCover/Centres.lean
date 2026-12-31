/-
Le Chen. Centres round the ring, W/4 apart, with every site within W of one. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.FourCover

/-- An interval shorter than L projects injectively modulo L. -/
lemma inj_interval (L : ℕ) (z r : ℤ) (h : 2*r < L) :
    InjOn (fun y : ℤ => (y : ZMod L)) (Icc (z - r) (z + r)) := by
  intro a ha b hb he
  have hd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp he
  have hlt : |b - a| < (L : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  linarith

private lemma gap_bounds {L : ℕ} {n : ℕ} {W C₀ : ℝ} (hW : 4 ≤ W) (hC : 2 ≤ C₀)
    (hL : C₀ * W ≤ L) (hn : n = ⌊2 * (L : ℝ) / W⌋₊) :
    0 < n ∧ (n : ℝ) ≤ 2 * L / W ∧ W / 2 ≤ (L : ℝ) / n ∧ (L : ℝ) / n ≤ 2 * W / 3 := by
  have hW0 : 0 < W := by linarith
  have hL2 : 2 * W ≤ (L : ℝ) := by nlinarith
  have hLpos : 0 < (L : ℝ) := by linarith
  have h4 : 4 ≤ 2 * (L : ℝ) / W := by
    rw [le_div_iff₀ hW0]
    linarith
  have hnle : (n : ℝ) ≤ 2 * L / W := hn ▸ Nat.floor_le (by positivity)
  have hngt : 2 * (L : ℝ) / W < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hnpos : (0 : ℝ) < n := by linarith
  refine ⟨by exact_mod_cast hnpos, hnle, ?_, ?_⟩
  · rw [le_div_iff₀ hnpos]
    have := (le_div_iff₀ hW0).mp hnle
    nlinarith
  · rw [div_le_iff₀ hnpos]
    have h1 : 2 * (L : ℝ) < (n + 1) * W := (div_lt_iff₀ hW0).mp hngt
    nlinarith

private lemma sep_ordered {L n k k' : ℕ} {g : ℝ} (hg : g = (L : ℝ) / n) (hn : 0 < n)
    (hk : k < n) (hkk : k' < k) (j : ℤ) :
    g - 1 ≤ |((⌊(k : ℝ) * L / n⌋ - ⌊(k' : ℝ) * L / n⌋ - j * L : ℤ) : ℝ)| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set c := ⌊(k : ℝ) * L / n⌋
  set c' := ⌊(k' : ℝ) * L / n⌋
  have h1 : (c : ℝ) ≤ (k : ℝ) * L / n := Int.floor_le _
  have h2 : (k : ℝ) * L / n < c + 1 := Int.lt_floor_add_one _
  have h3 : (c' : ℝ) ≤ (k' : ℝ) * L / n := Int.floor_le _
  have h4 : (k' : ℝ) * L / n < c' + 1 := Int.lt_floor_add_one _
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hkk' : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hkk
  have hLn : (L : ℝ) = n * g := by rw [hg]; field_simp
  have e1 : (k : ℝ) * L / n = k * g := by rw [hg]; ring
  have e2 : (k' : ℝ) * L / n = k' * g := by rw [hg]; ring
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  have lo : g - 1 < (c : ℝ) - c' := by nlinarith
  have hi : (c : ℝ) - c' < L - g + 1 := by rw [hLn]; nlinarith
  push_cast
  rcases le_or_gt j 0 with hj | hj
  · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    have : 0 ≤ -(j : ℝ) * L := by
      have : (0 : ℝ) ≤ L := by positivity
      nlinarith
    exact (by linarith : g - 1 ≤ _).trans (le_abs_self _)
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have : (L : ℝ) ≤ j * L := by
      have : (0 : ℝ) ≤ L := by positivity
      nlinarith
    exact (by linarith : g - 1 ≤ _).trans (neg_le_abs _)

/-- Floor centres of n equal arcs, with n = ⌊2L/W⌋. -/
lemma centres_exist (L : ℕ) (W C₀ : ℝ) (hW : 4 ≤ W) (hC : 2 ≤ C₀) (hL : C₀ * W ≤ L) :
    ∃ cs : Finset ℤ, (cs.card : ℝ) ≤ C₀ * L / W ∧
      (∀ y : ℤ, ∃ z ∈ cs, ∃ k : ℤ, |((y - z - k*L : ℤ) : ℝ)| ≤ W) ∧
      (∀ z ∈ cs, ∀ z' ∈ cs, z ≠ z' → ∀ k : ℤ, W/4 ≤ |((z - z' - k*L : ℤ) : ℝ)|) := by
  obtain ⟨hn0, hnle, hglo, hghi⟩ := gap_bounds hW hC hL rfl
  set n := ⌊2 * (L : ℝ) / W⌋₊
  have hW0 : 0 < W := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hLpos : (0 : ℝ) < L := by nlinarith
  let c : ℕ → ℤ := fun k => ⌊(k : ℝ) * L / n⌋
  refine ⟨(Finset.range n).image c, ?_, ?_, ?_⟩
  · have hc := Finset.card_image_le (s := Finset.range n) (f := c)
    rw [Finset.card_range] at hc
    have hc' : ((Finset.range n).image c).card ≤ (n : ℝ) := by exact_mod_cast hc
    refine hc'.trans (hnle.trans ?_)
    rw [div_le_div_iff_of_pos_right hW0]
    nlinarith
  · intro y
    have hLz : (0 : ℤ) < L := by exact_mod_cast hLpos
    set y₀ := y % (L : ℤ)
    have hy0 : 0 ≤ y₀ := Int.emod_nonneg _ hLz.ne'
    have hy1 : y₀ < L := Int.emod_lt_of_pos _ hLz
    have hyy : (L : ℤ) * (y / L) + y₀ = y := Int.mul_ediv_add_emod y L
    have hy0r : (0 : ℝ) ≤ y₀ := by exact_mod_cast hy0
    have hy1r : (y₀ : ℝ) < L := by exact_mod_cast hy1
    set k := ⌊(y₀ : ℝ) * n / L⌋₊
    have hk1 : (k : ℝ) ≤ y₀ * n / L := Nat.floor_le (by positivity)
    have hk2 : (y₀ : ℝ) * n / L < k + 1 := Nat.lt_floor_add_one _
    have hkn : k < n := by
      have : (y₀ : ℝ) * n / L < n := by
        rw [div_lt_iff₀ hLpos]
        nlinarith
      exact_mod_cast hk1.trans_lt this
    refine ⟨c k, Finset.mem_image_of_mem c (Finset.mem_range.mpr hkn), y / L, ?_⟩
    have hc1 : (c k : ℝ) ≤ (k : ℝ) * L / n := Int.floor_le _
    have hc2 : (k : ℝ) * L / n < c k + 1 := Int.lt_floor_add_one _
    have hkL : (k : ℝ) * L / n ≤ y₀ := by
      rw [div_le_iff₀ hnpos]
      have := (le_div_iff₀ hLpos).mp hk1
      linarith
    have hkL2 : (y₀ : ℝ) < (k + 1) * L / n := by
      rw [lt_div_iff₀ hnpos]
      have := (div_lt_iff₀ hLpos).mp hk2
      linarith
    have he : y - c k - y / L * L = y₀ - c k := by linarith
    rw [he]
    have hsplit : ((k : ℝ) + 1) * L / n = k * L / n + L / n := by ring
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  · intro z hz z' hz' hne j
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hz'
    have hkk : k ≠ k' := fun h => hne (h ▸ rfl)
    have hsep : W / 4 ≤ (L : ℝ) / n - 1 := by linarith
    rcases lt_or_gt_of_ne hkk with h | h
    · have := sep_ordered (L := L) rfl hn0 (Finset.mem_range.mp hk') h (-j)
      refine hsep.trans (this.trans_eq ?_)
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    · exact hsep.trans (sep_ordered (L := L) rfl hn0 (Finset.mem_range.mp hk) h j)

end TetrominoDeposition.Ring.FourCover
