/-
Le Chen. Order the choices before the search for an interval of little change. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Interval
public import TetrominoDeposition.Cell.PhysicalExcess.ScaleBounds

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

lemma anchor_index {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ c^2*(n:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / c^2)
  have h₀ := (show 0 < 2 / c^2 by positivity).trans hn
  exact ⟨n,Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h₀.ne'),
    (div_le_iff₀' (by positivity)).mp hn.le⟩

/-- Choose a common multiple for the independent join, an allowed change
of width per unit time and a length for the paired telescope. -/
lemma error_budget {C δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (m K : ℕ) (η : ℝ), 1 ≤ m ∧ 0 < η ∧ η ≤ ρ ∧ η ≤ 1 ∧
      2 * (δ/8 + C / Real.sqrt m) + η ≤ δ ∧ 2*(1+C) < (K:ℝ)*(δ/8) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((C / (δ/8))^2)
  have hm₀ := (sq_nonneg _).trans_lt hm
  have hb : C / (δ/8) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le hm.le
  have ha : C / Real.sqrt m ≤ δ/8 :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hm₀)).mpr ((div_le_iff₀' (by positivity)).mp hb)
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(1+C)/(δ/8))
  refine ⟨m,K,min ρ (δ/2), Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hm₀.ne'),
    lt_min hr (by positivity), min_le_left _ _, (min_le_left _ _).trans hr'.le,
    ?_, (div_lt_iff₀ (by positivity)).mp hK⟩
  linarith only [ha, min_le_right ρ (δ/2)]

lemma start_index (p : ℝ) (n : ℕ) :
    ∃ L : ℕ, n ≤ L ∧ 2*p^2*(n:ℝ) ≤ L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*p^2*(n:ℝ))
  exact ⟨max n L, le_max_left _ _,hL.le.trans (by exact_mod_cast le_max_right n L)⟩

/-- The anchor lies between the bottom scale s and the first tested age. -/
lemma anchor_small {v B : ℝ → ℝ} {s : Time} {n J : ℕ} {η c : ℝ}
    (hB : PhysicalScaleProps v B) (hs : 0 < (s:ℝ)) (hn : 1 ≤ n)
    (hc : 0 < c) (hcn : 2 ≤ c^2*(n:ℝ)) (hnJ : n ≤ J)
    (hf : FlatInterval B s J η) (he : η ≤ 1) :
    (1 / B (age s n)) * B s ≤ c := by
  have ht := age_mono s hnJ
  rw [age_coe s J] at ht
  have hsn := age_ge s hn
  have h := hf _ _ le_rfl hsn ht
  exact slope_small hB hs (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (age_coe s n) hc hcn
    (h.trans (mul_le_mul_of_nonneg_right (by linarith only [he])
      (div_nonneg (sq_nonneg _) (hs.le.trans hsn))))

end TetrominoDeposition.Cell.PhysicalExcess
