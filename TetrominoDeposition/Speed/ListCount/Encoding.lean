/-
Le Chen. ListCount: encoding centre lists by finite sets of
(position, jump) pairs, and a finite-set cardinality bound.
-/
module

public import TetrominoDeposition.Speed.ListCount.Variation
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Speed
namespace ListCount

/-- The set of centre lists followed by admissible sequences of `k` sites. -/
def centreSet (ρ : ℝ) (k : ℕ) (V : ℝ) : Set (Fin k → ℤ) :=
  {c | ∃ z : ℕ → ℝ, z 0 = 0 ∧
    (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V ∧ ∀ i : Fin k, c i = follow ρ z i}

/-- Universe of position and jump pairs. -/
def pairUniv (k B : ℕ) : Finset (ℕ × ℤ) :=
  (range (k - 1)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))

/-- The finite set of candidate change-pair sets. -/
def tfin (k B M : ℕ) : Finset (Finset (ℕ × ℤ)) :=
  (pairUniv k B).powerset.filter (fun G => G.card ≤ M)

/-- Jump of a centre function on `Fin k` at natural step index `i`. -/
def jumpAt {k : ℕ} (c : Fin k → ℤ) (i : ℕ) : ℤ :=
  if h : i + 1 < k then c ⟨i + 1, h⟩ - c ⟨i, by omega⟩ else 0

/-- Finite set of `(position, jump)` pairs at change positions. -/
def gmapFin (k : ℕ) (c : Fin k → ℤ) : Finset (ℕ × ℤ) :=
  ((range (k - 1)).filter (fun i => jumpAt c i ≠ 0)).image (fun i => (i, jumpAt c i))

lemma jumpAt_eq_sub {k : ℕ} (c : Fin k → ℤ) {i : ℕ} (hi : i + 1 < k) :
    jumpAt c i = c ⟨i + 1, hi⟩ - c ⟨i, by omega⟩ := by
  unfold jumpAt
  rw [dite_eq_left hi]

lemma jumpAt_of_follow {k : ℕ} {ρ : ℝ} {z : ℕ → ℝ} {c : Fin k → ℤ}
    (hc : ∀ i : Fin k, c i = follow ρ z i) {i : ℕ} (hi : i < k - 1) :
    jumpAt c i = follow ρ z (i + 1) - follow ρ z i := by
  have hi1 : i + 1 < k := by omega
  have hjc := jumpAt_eq_sub c hi1
  rw [hjc]
  have h1 : c ⟨i + 1, hi1⟩ = follow ρ z (i + 1) := hc ⟨i + 1, hi1⟩
  have h0 : c ⟨i, by omega⟩ = follow ρ z i := hc ⟨i, by omega⟩
  rw [h1, h0]

lemma filter_eq_changes {k : ℕ} {ρ : ℝ} {z : ℕ → ℝ} {c : Fin k → ℤ}
    (hc : ∀ i : Fin k, c i = follow ρ z i) :
    (range (k - 1)).filter (fun i => jumpAt c i ≠ 0) =
      changes k (follow ρ z) := by
  ext i
  by_cases hi : i < k - 1
  · have himem : i ∈ range (k - 1) := Finset.mem_range.mpr hi
    have hj := jumpAt_of_follow hc hi
    simp [changes, himem, hj, sub_ne_zero]
  · have himem : i ∉ range (k - 1) := by simpa using hi
    simp [changes, himem]

lemma pairUniv_card_le (k B : ℕ) : (pairUniv k B).card ≤ k * (2 * B + 1) := by
  unfold pairUniv
  rw [Finset.card_product, Finset.card_range]
  have hIcc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card ≤ 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  exact Nat.mul_le_mul (Nat.sub_le k 1) hIcc

lemma gmapFin_mem_tfin {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} {V : ℝ} {B M : ℕ}
    (hM : 2 * V / ρ ≤ (M : ℝ)) (hB : 1 + V / ρ ≤ (B : ℝ))
    {c : Fin k → ℤ} (hcS : c ∈ centreSet ρ k V) :
    gmapFin k c ∈ tfin k B M := by
  obtain ⟨z, hz0, hvar, hc⟩ := hcS
  have hfilter := filter_eq_changes hc
  simp only [tfin, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro p hp
    simp only [gmapFin, Finset.mem_image] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi_ch : i ∈ changes k (follow ρ z) := by rw [← hfilter]; exact hi
    have hi_rng : i ∈ range (k - 1) := Finset.mem_range.mpr (mem_changes.mp hi_ch).1
    have hieq := jumpAt_of_follow hc (mem_changes.mp hi_ch).1
    have hreal : |(jumpAt c i : ℝ)| ≤ (B : ℝ) := by
      rw [hieq, Int.cast_sub]
      exact (jump_abs_le_real hρ hz0 hvar hi_ch).trans hB
    have hint : |jumpAt c i| ≤ (B : ℤ) := by exact_mod_cast hreal
    simp only [pairUniv, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hi_rng, (abs_le.mp hint).1, (abs_le.mp hint).2⟩
  · have hcard_eq : (gmapFin k c).card = (changes k (follow ρ z)).card := by
      have hinj : Function.Injective (fun i => (i, jumpAt c i)) := by
        intro a b h
        exact congrArg Prod.fst h
      simp only [gmapFin]
      rw [hfilter, Finset.card_image_of_injective _ hinj]
    rw [hcard_eq]
    have hleR : ((changes k (follow ρ z)).card : ℝ) ≤ (M : ℝ) :=
      (changes_card_le hρ hz0 hvar).trans hM
    exact_mod_cast hleR

lemma gmapFin_injOn (ρ : ℝ) (k : ℕ) (V : ℝ) :
    Set.InjOn (gmapFin k) (centreSet ρ k V) := by
  intro c1 hc1S c2 hc2S hg
  obtain ⟨z1, hz10, hvar1, hc1⟩ := hc1S
  obtain ⟨z2, hz20, hvar2, hc2⟩ := hc2S
  have hj_eq : ∀ i, i < k - 1 → jumpAt c1 i = jumpAt c2 i := by
    intro i hi
    by_cases h1 : jumpAt c1 i = 0
    · by_contra h2
      have hm2 : (i, jumpAt c2 i) ∈ gmapFin k c2 :=
        Finset.mem_image.mpr ⟨i, by simp [Finset.mem_filter, hi, show jumpAt c2 i ≠ 0 from fun h0 => h2 (h1.trans h0.symm)], rfl⟩
      rw [← hg] at hm2
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm2
      simp only [Prod.mk.injEq] at hjeq
      have hmemj : jumpAt c1 j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [hjeq.1] at hmemj
      exact hmemj h1
    · have hm1 : (i, jumpAt c1 i) ∈ gmapFin k c1 :=
        Finset.mem_image.mpr ⟨i, by simp [Finset.mem_filter, hi, h1], rfl⟩
      rw [hg] at hm1
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm1
      simp only [Prod.mk.injEq] at hjeq
      have hji : j = i := hjeq.1
      subst hji
      exact hjeq.2.symm
  have hval : ∀ (n : ℕ) (hn : n < k), c1 ⟨n, hn⟩ = c2 ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
        intro hn
        have e1 : c1 ⟨0, hn⟩ = 0 := by simpa [follow] using hc1 ⟨0, hn⟩
        have e2 : c2 ⟨0, hn⟩ = 0 := by simpa [follow] using hc2 ⟨0, hn⟩
        exact e1.trans e2.symm
    | succ n ih =>
        intro hn
        have hjn : n < k - 1 := by omega
        have hs := hj_eq n hjn
        rw [jumpAt_eq_sub c1 (by omega), jumpAt_eq_sub c2 (by omega)] at hs
        have ihn := ih (by omega)
        omega
  funext i
  exact hval i.val i.isLt

lemma card_finsets_card_le {α : Type*} [DecidableEq α] (U : Finset α) (M : ℕ) :
    (U.powerset.filter (fun G => G.card ≤ M)).card ≤
      (M + 1) * (U.card + 1) ^ M := by
  have hsub : (U.powerset.filter (fun G => G.card ≤ M)) ⊆
      (range (M + 1)).biUnion (fun m => U.powersetCard m) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_powerset] at hG
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨G.card, by omega, hG.1, rfl⟩
  have hdisj : ((range (M + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => U.powersetCard m) := by
    intro m hm n hn hmn
    apply Finset.disjoint_left.mpr
    intro G hG1 hG2
    simp only [Finset.mem_powersetCard] at hG1 hG2
    omega
  calc (U.powerset.filter (fun G => G.card ≤ M)).card
      ≤ ((range (M + 1)).biUnion (fun m => U.powersetCard m)).card :=
        Finset.card_le_card hsub
    _ = ∑ m ∈ range (M + 1), (U.powersetCard m).card := Finset.card_biUnion hdisj
    _ = ∑ m ∈ range (M + 1), U.card.choose m := by
        simp [Finset.card_powersetCard]
    _ ≤ ∑ _m ∈ range (M + 1), (U.card + 1) ^ M := by
        apply Finset.sum_le_sum
        intro m hm
        have hmM : m ≤ M := by simpa using (Finset.mem_range.mp hm)
        have h1 : U.card.choose m ≤ U.card ^ m := Nat.choose_le_pow U.card m
        have h2 : U.card ^ m ≤ (U.card + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        have h3 : (U.card + 1) ^ m ≤ (U.card + 1) ^ M :=
          Nat.pow_le_pow_right (by omega) hmM
        omega
    _ = (M + 1) * (U.card + 1) ^ M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp

lemma centreSet_finite_and_card_le {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} {V : ℝ} {B M : ℕ}
    (hM : 2 * V / ρ ≤ (M : ℝ)) (hB : 1 + V / ρ ≤ (B : ℝ)) :
    (centreSet ρ k V).Finite ∧
      (centreSet ρ k V).ncard ≤ (M + 1) * ((pairUniv k B).card + 1) ^ M := by
  have hmem : ∀ c ∈ centreSet ρ k V,
      gmapFin k c ∈ (↑(tfin k B M) : Set (Finset (ℕ × ℤ))) := by
    intro c hc
    exact gmapFin_mem_tfin hρ hM hB hc
  have hinj := gmapFin_injOn ρ k V
  have hsetfin : ((↑(tfin k B M) : Set (Finset (ℕ × ℤ)))).Finite :=
    Finset.finite_toSet _
  have hncard_nat : (centreSet ρ k V).ncard ≤ (tfin k B M).card := by
    have h := Set.ncard_le_ncard_of_injOn (gmapFin k) hmem hinj hsetfin
    simpa using h
  have henc : (centreSet ρ k V).encard ≤ ((tfin k B M).card : ENat) := by
    have h := Set.encard_le_encard_of_injOn (f := gmapFin k)
      (by intro c hc; exact hmem c hc) hinj
    rwa [Set.encard_coe_eq_coe_finsetCard] at h
  have hfin : (centreSet ρ k V).Finite := Set.finite_of_encard_le_coe henc
  refine ⟨hfin, ?_⟩
  have hT := card_finsets_card_le (pairUniv k B) M
  simp only [tfin] at hncard_nat
  exact hncard_nat.trans hT

end ListCount
end TetrominoDeposition.Speed
