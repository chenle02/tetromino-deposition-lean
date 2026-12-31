/-
Le Chen. Count the two kinds of local tests of one size. Book, Chapter 20. Uses the
same count as Cell.SlabRegionClosure for the unit mesh.
-/
module

public import TetrominoDeposition.Cell.SlabRegionNumbers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical

/-- A depth test uses two mesh times and one site. A spatial comparison
uses one mesh time, two sites, and one index in the geometric sequence. -/
abbrev WindowIndex (J : ℕ) (S : Finset ℤ) :=
  (Fin J × Fin J × ↥S) ⊕ (Fin J × ↥S × ↥S × ℕ)

lemma window_count {A G Q : ℝ} (hA : 1 < A) (hG : 1 ≤ G) (hQ : 1 ≤ Q) :
    ∃ K₃ : ℝ, 1 ≤ K₃ ∧ ∀ (R : Time) (h : ℝ) (i : ℤ), 296 ≤ h → h ≤ R → (R:ℝ) ≤ h^Q →
      let W := ⌈G * R⌉₊
      let S := Finset.Icc (i - (W:ℤ)) (i + W)
      let J := ⌈(R:ℝ)⌉₊ + 2
      ∀ Y : WindowIndex J S → ℝ, (∀ e, h/296 ≤ Y e) →
        (∀ e : Fin J × ↥S × ↥S × ℕ, A^e.2.2.2 ≤ Y (.inr e)) →
        ∀ K : ℝ, K₃ ≤ K → ∀ j : ℕ, {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e}.encard ≤
          ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  classical
  obtain ⟨K₃,hK₃,count⟩ := Cell.Slab.count_room hA hG hQ
  refine ⟨K₃,hK₃,?_⟩
  intro R h i hh hhR hRQ W S J Y hY hpow K hK j
  let ι := WindowIndex J S
  have hR1 : (1:ℝ) ≤ R := by linarith
  rcases eq_empty_or_nonempty {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e} with g | ⟨e₀,he₀,-⟩
  · rw [g]; simp
  let q := ⌊(2:ℝ)^j / (A-1)⌋₊ + 1
  let T : Finset ι := Finset.disjSum Finset.univ
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range q)
  have a1 : 0 < A - 1 := by linarith
  have two : (0:ℝ) < 2^j := by positivity
  have sub : {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e} ⊆ (T : Set ι) := by
    rintro (e | e) ⟨he,-⟩
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
    · have g₁ : A^(e.2.2.2) ≤ 2^j := (hpow e).trans he
      have g₂ := one_add_mul_le_pow (show (-2:ℝ) ≤ A - 1 by linarith) e.2.2.2
      rw [show 1 + (A - 1) = A by ring] at g₂
      have g₃ : (e.2.2.2:ℝ) ≤ 2^j / (A-1) := by rw [le_div_iff₀ a1]; linarith
      have g₄ : e.2.2.2 < q := Nat.lt_succ_of_le (Nat.le_floor g₃)
      exact Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨Finset.mem_univ _,Finset.mem_range.2 g₄⟩⟩⟩)
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  have card : T.card = J * J * S.card + J * S.card * S.card * q := by
    refine (Finset.card_disjSum _ _).trans ?_
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Finset.card_range]
    ring
  have cS : (S.card:ℝ) ≤ 5 * G * R := by
    have e : S.card = 2 * W + 1 := by simp only [S, Int.card_Icc]; omega
    have w := (Nat.ceil_lt_add_one (show 0 ≤ G * R by positivity)).le
    have gr : 1 ≤ G * R := one_le_mul_of_one_le_of_one_le hG hR1
    rw [e]; push_cast
    change (W:ℝ) ≤ _ at w
    linarith
  have cJ : (J:ℝ) ≤ 4 * R := by
    have w := (Nat.ceil_lt_add_one (show (0:ℝ) ≤ R by linarith)).le
    simp only [J]; push_cast; linarith
  have cq : (q:ℝ) ≤ (1 + 2^j) / (A-1) + 1 := by
    have w := Nat.floor_le (show 0 ≤ (2:ℝ)^j / (A-1) by positivity)
    have : (2:ℝ)^j / (A-1) ≤ (1 + 2^j) / (A-1) := by gcongr; linarith
    simp only [q]; push_cast; linarith
  have hX : h ≤ 296 * (1 + 2^j) := by
    have := (hY e₀).trans he₀
    linarith
  have g := count R h (1 + 2^j) J S.card q hR1 (by linarith) hRQ hX (by linarith) cJ cS cq
  rw [← card] at g
  have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith
  have g' : (T.card:ℝ) ≤ K * (1 + (2:ℝ)^j)^K := by
    refine g.trans (mul_le_mul hK
      (Real.rpow_le_rpow_of_exponent_le b1 hK) (by positivity)
      (by linarith))
  exact_mod_cast (Nat.cast_le (α := ℝ)).1 (g'.trans (Nat.le_ceil _))

end TetrominoDeposition.Sh.Contacts
