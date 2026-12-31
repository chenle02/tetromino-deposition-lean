/-
Le Chen. Unit (iii) AffineTails: an exponential bound `3^m` after multiplying by
`(1/4)^V` for any finite set `S` of integer jump vectors of length `m` with total
absolute jump at most `V`. When `V <= C0 * m` this gives `S.card <= A^m` with `A`
independent of `m` and `V` — the list count for consecutive stops.
-/
module

public import TetrominoDeposition.Speed.AffineTails.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Pi
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace TetrominoDeposition.Speed.AffineTails

lemma card_int_vec_l1_le {m : ℕ} (S : Finset (Fin m → ℤ)) {V : ℕ}
    (hV : ∀ d ∈ S, ∑ j : Fin m, (d j).natAbs ≤ V) :
    (S.card : ℝ) * ((1 : ℝ) / 4) ^ V ≤ 3 ^ m := by
  classical
  have hr0 : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
  have hr1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hsub : S ⊆ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ)) := by
    intro d hd
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hnat : (d j).natAbs ≤ V := by
      have hle : (d j).natAbs ≤ ∑ i : Fin m, (d i).natAbs := by
        apply Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      exact le_trans hle (hV d hd)
    have hz : (-(V : ℤ)) ≤ (d j : ℤ) ∧ (d j : ℤ) ≤ (V : ℤ) := by
      have hcast : ((d j).natAbs : ℤ) ≤ (V : ℤ) := by exact_mod_cast hnat
      omega
    exact hz
  have hweight : ∀ d ∈ S, ((1 : ℝ) / 4) ^ V ≤ ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs := by
    intro d hd
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hr0 hr1 (hV d hd)
  have hinner : ∀ _j : Fin m,
      ∑ d ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((1 : ℝ) / 4) ^ d.natAbs ≤ (3 : ℝ) := by
    intro j
    have h1 : ∑ d ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((1 : ℝ) / 4) ^ d.natAbs ≤
        2 * ∑ n ∈ Finset.range (V + 1), ((1 : ℝ) / 4) ^ n := by
      apply sum_int_abs_le_two_sum_range (fun n => pow_nonneg hr0 n)
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hV0 : (0 : ℤ) ≤ (V : ℤ) := by positivity
      omega
    have h2 := sum_range_geom_le (q := (1 : ℝ) / 4) hr0 (by norm_num) V
    have hnum : (2 : ℝ) * (1 - (1 : ℝ) / 4)⁻¹ ≤ 3 := by norm_num
    have h3 : (2 : ℝ) * ∑ n ∈ Finset.range (V + 1), ((1 : ℝ) / 4) ^ n ≤ 2 * (1 - (1 : ℝ) / 4)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith
  have hbox_sum : ∑ d ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ)),
      ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs ≤ 3 ^ m := by
    have heq : (∑ d ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ)),
        ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs) =
        ∏ _j : Fin m, (∑ d ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((1 : ℝ) / 4) ^ d.natAbs) :=
      Finset.sum_prod_piFinset (Finset.Icc (-(V : ℤ)) (V : ℤ))
        (fun (_ : Fin m) (d : ℤ) => ((1 : ℝ) / 4) ^ d.natAbs)
    rw [heq]
    calc ∏ _j : Fin m, (∑ d ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((1 : ℝ) / 4) ^ d.natAbs)
        ≤ ∏ _j : Fin m, (3 : ℝ) := by
          gcongr with j
          exact hinner j
      _ = 3 ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS_le : ∑ d ∈ S, ((1 : ℝ) / 4) ^ V ≤
      ∑ d ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ)),
        ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs := by
    calc ∑ d ∈ S, ((1 : ℝ) / 4) ^ V ≤ ∑ d ∈ S, ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs :=
          Finset.sum_le_sum hweight
      _ ≤ ∑ d ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ)),
            ∏ j : Fin m, ((1 : ℝ) / 4) ^ (d j).natAbs := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          exact Finset.prod_nonneg (fun j _ => pow_nonneg hr0 _)
  have hconst : ∑ d ∈ S, ((1 : ℝ) / 4) ^ V = (S.card : ℝ) * ((1 : ℝ) / 4) ^ V := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith


/-- For `V <= c0 * m` and total absolute jump at most `V`, `(S.card : ℝ) <= A^m` with
constant base `A = 3 / (1/4)^c0` independent of `m`. -/
lemma card_int_vec_le_const_pow {c0 : ℕ} {m : ℕ} (S : Finset (Fin m → ℤ)) {V : ℕ}
    (hV : ∀ d ∈ S, ∑ j : Fin m, (d j).natAbs ≤ V) (hVm : V ≤ c0 * m) :
    (S.card : ℝ) ≤ ((3 : ℝ) / ((1 : ℝ) / 4) ^ c0) ^ m := by
  have hr0 : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
  have hr1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hbase := card_int_vec_l1_le S hV
  have hp0 : (0 : ℝ) < ((1 : ℝ) / 4) ^ (c0 * m) := by positivity
  have hpow : (S.card : ℝ) * ((1 : ℝ) / 4) ^ (c0 * m) ≤ 3 ^ m := by
    apply le_trans _ hbase
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (S.card : ℝ))
    exact pow_le_pow_of_le_one hr0 hr1 hVm
  have heq : ((1 : ℝ) / 4) ^ (c0 * m) = (((1 : ℝ) / 4) ^ c0) ^ m := by
    rw [pow_mul]
  rw [heq] at hpow
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (((1 : ℝ) / 4) ^ c0) ^ m)).mpr hpow
  rw [← div_pow] at hdiv
  exact hdiv

end AffineTails
end TetrominoDeposition.Speed
