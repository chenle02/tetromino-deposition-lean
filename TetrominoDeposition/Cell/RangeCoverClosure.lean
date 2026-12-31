/-
Le Chen. Proof of `RangeFromCover`: the first local test of S:fixed-inputs, Chapter 15, by the
derivation.
-/
module

public import TetrominoDeposition.Cell.RangeCoverTarget
public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.RangeCoverNumbers

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply RangeNumbers

universe u

/-- A finite union of tests in one region is a test in that region. -/
lemma isLocal_biUnion {ι : Type*} {R : Tag → Set Time} (s : Finset ι) {G : ι → Set ClockField}
    (h : ∀ i ∈ s, IsLocal R (G i)) : IsLocal R (⋃ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_empty R
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i s)).union
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rangeFromCover : RangeFromCover.{u} := by
  classical
  intro α _ hcov om hom hom1
  obtain ⟨D, _, H⟩ := hcov
  obtain ⟨A, C, c, hA, hC, hc, H⟩ := H om hom hom1
  have hA0 : 0 < A := by linarith
  have hK : 1 < 2 * C + 1 := by linarith
  obtain ⟨lev, hlev⟩ := exists_level hK hA
  obtain ⟨C', c', hC', hc', htot⟩ := total (om := om) hA hC hc hK.le hom1
  refine ⟨C', c', hC', hc', fun a ζ ρ hρ => ?_⟩
  have hr : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  -- the cover of the pair (i, i+n), for every i and n ≥ 1
  have ex : ∀ (i : ℤ) (n : ℕ), ∃ F : ℕ → Set ClockField, 1 ≤ n →
      (∀ j, IsLocal (box a (C * scaleAt (n+ρ) A j).toNNReal i (C * scaleAt (n+ρ) A j)) (F j)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, (1:ℝ)*n + ρ <
            |rest (N ω) (marks (B ω)) a (i+n) - rest (N ω) (marks (B ω)) a i| →
          ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
        ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤ C * (1 + scaleAt (n+ρ) A j)^C *
          Real.exp (-(c * (1:ℝ)^D * scaleAt (n+ρ) A j * A^(-((j:ℝ)*om)))) := by
    intro i n
    by_cases hn : 1 ≤ n
    · obtain ⟨F, h1, h2⟩ := H a i n hn 1 ρ one_pos le_rfl (by linarith)
      exact ⟨F, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hn⟩
  choose F hF using ex
  let J : ℕ → Finset ℕ := fun e =>
    (Finset.range (⌊(2:ℝ)^e / (A-1)⌋₊ + 1)).filter fun j => lev j = e
  have hAlev : ∀ j, A^j ≤ (2:ℝ)^(lev j) := fun j => by
    have : 0 < A^j := pow_pos hA0 j
    nlinarith [(hlev j).1]
  have hJ : ∀ j, j ∈ J (lev j) := fun j =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (level_lt hA (hAlev j)), rfl⟩
  refine ⟨fun e => ⋃ n ∈ Finset.Icc 1 ρ, ⋃ j ∈ J e, (F ζ n j ∪ F (ζ - n) n j), ?_, ?_⟩
  · intro e
    refine isLocal_biUnion _ fun n hn => isLocal_biUnion _ fun j hj => ?_
    obtain ⟨hn1, hnρ⟩ := Finset.mem_Icc.1 hn
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hj
    have hnr : (n:ℝ) ≤ ρ := by exact_mod_cast hnρ
    have hp : 1 ≤ A^j := one_le_pow₀ hA.le
    have hrad : (ρ:ℝ) + C * scaleAt (n+ρ) A j ≤ (2:ℝ)^(lev j) * ρ := by
      calc (ρ:ℝ) + C * scaleAt (n+ρ) A j ≤ ρ * A^j + C * ((2*ρ) * A^j) := by
            unfold scaleAt
            gcongr
            · exact le_mul_of_one_le_right (by linarith) hp
            · linarith
        _ = (2*C+1) * A^j * ρ := by ring
        _ ≤ _ := by gcongr; exact (hlev j).1
    have hdur : (C * scaleAt (n+ρ) A j).toNNReal ≤ ((2:ℝ)^(lev j) * ρ).toNNReal :=
      Real.toNNReal_le_toNNReal (by linarith)
    refine IsLocal.union
      (((hF ζ n hn1).1 j).mono (box_mono hdur ?_))
      (((hF (ζ - n) n hn1).1 j).mono (box_mono hdur ?_))
    · rw [sub_self, abs_zero]; linarith
    · have : |((ζ - n : ℤ):ℝ) - ζ| = n := by
        push_cast; rw [sub_sub_cancel_left, abs_neg, Nat.abs_cast]
      rw [this]; linarith
  · intro Ω _ P _ N B hM
    constructor
    · have hp := fun (n : ℕ) (hn : 1 ≤ n) => ((hF ζ n hn).2 Ω P N B hM).1
      have hm := fun (n : ℕ) (hn : 1 ≤ n) => ((hF (ζ - n) n hn).2 Ω P N B hM).1
      filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hp n),
        ae_all_iff.2 fun n => ae_all_iff.2 (hm n)] with ω h1 h2
      rintro ⟨k, hk, hdev⟩
      have fin : ∀ (n j : ℕ), 1 ≤ n → n ≤ ρ →
          (fieldOf (N ω) (B ω) ∈ F ζ n j ∨ fieldOf (N ω) (B ω) ∈ F (ζ - n) n j) →
          ∃ e, fieldOf (N ω) (B ω) ∈
            ⋃ n ∈ Finset.Icc 1 ρ, ⋃ j ∈ J e, (F ζ n j ∪ F (ζ - n) n j) :=
        fun n j hn1 hnρ h => ⟨lev j, mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨hn1, hnρ⟩,
          mem_iUnion₂.2 ⟨j, hJ j, h⟩⟩⟩
      have hthr : ∀ n : ℕ, n ≤ ρ → (1:ℝ)*n + ρ ≤ 2 * ρ := fun n h => by
        have : (n:ℝ) ≤ ρ := by exact_mod_cast h
        linarith
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg (k - ζ))
      have hnρ : n ≤ ρ := by omega
      rcases Nat.eq_zero_or_pos n with h0 | hn1
      · have : k = ζ := by
          have : |k - ζ| = 0 := by rw [hn, h0]; rfl
          linarith [abs_eq_zero.1 this]
        rw [this, sub_self, abs_zero] at hdev
        linarith
      rcases abs_choice (k - ζ) with h | h
      · have hk' : k = ζ + n := by omega
        rw [hk'] at hdev
        obtain ⟨j, hj⟩ := h1 n hn1 ((hthr n hnρ).trans_lt hdev)
        exact fin n j hn1 hnρ (Or.inl hj)
      · have hk' : k = ζ - n := by omega
        rw [hk', abs_sub_comm] at hdev
        obtain ⟨j, hj⟩ := h2 n hn1 (by
          rw [sub_add_cancel]; exact (hthr n hnρ).trans_lt hdev)
        exact fin n j hn1 hnρ (Or.inr hj)
    · intro e
      refine le_trans ?_ (htot ρ e hρ)
      set T := C * (1 + 2 * ((2:ℝ)^e * ρ))^C *
          Real.exp (-(c/(2*(2*C+1)) * ((2:ℝ)^e * ρ)^(1-om))) with hT
      have hT0 : 0 ≤ T := by positivity
      have one : ∀ (i : ℤ) (n j : ℕ), 1 ≤ n → n ≤ ρ → lev j = e →
          P.real {ω | fieldOf (N ω) (B ω) ∈ F i n j} ≤ T := fun i n j hn1 hnρ hj =>
        (((hF i n hn1).2 Ω P N B hM).2 j).trans
          (term_le hA hC hc hK.le hom hρ hnρ (hj ▸ (hlev j).1) (hj ▸ (hlev j).2))
      have es : {ω | fieldOf (N ω) (B ω) ∈
            ⋃ n ∈ Finset.Icc 1 ρ, ⋃ j ∈ J e, (F ζ n j ∪ F (ζ - n) n j)} =
          ⋃ n ∈ Finset.Icc 1 ρ, ⋃ j ∈ J e,
            ({ω | fieldOf (N ω) (B ω) ∈ F ζ n j} ∪
              {ω | fieldOf (N ω) (B ω) ∈ F (ζ - n) n j}) := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_union]
      rw [es]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ρ, P.real (⋃ j ∈ J e,
              ({ω | fieldOf (N ω) (B ω) ∈ F ζ n j} ∪
                {ω | fieldOf (N ω) (B ω) ∈ F (ζ - n) n j})) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ρ, ∑ j ∈ J e, 2 * T := by
            refine Finset.sum_le_sum fun n hn => (measureReal_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun j hj => (measureReal_union_le _ _).trans ?_)
            obtain ⟨hn1, hnρ⟩ := Finset.mem_Icc.1 hn
            have hl := (Finset.mem_filter.1 hj).2
            linarith [one ζ n j hn1 hnρ hl, one (ζ - n) n j hn1 hnρ hl]
        _ = (ρ:ℝ) * ((J e).card * (2 * T)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have : ((J e).card : ℝ) ≤ ((⌊(2:ℝ)^e / (A-1)⌋₊ + 1 : ℕ) : ℝ) := by
              exact Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
            gcongr

end TetrominoDeposition.Cell
