/-
Le Chen. Counted pairs against good centres on the grids of all scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsTests

@[expose] public section

open Finset

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count

/-- Double counting. Each q in A has a good centre at m scales at least, and each centre
represents at most R of them. -/
lemma grid_count {Q Z ι : Type*} [DecidableEq Z] (A : Finset Q) (J : Finset ι) (c : ι → Q → Z)
    (E : ι → Finset Z) (R : ι → ℕ) (m : ℕ)
    (hm : ∀ q ∈ A, m ≤ (J.filter fun j => c j q ∈ E j).card)
    (hR : ∀ j ∈ J, ∀ z, (A.filter fun q => c j q = z).card ≤ R j) :
    m * A.card ≤ ∑ j ∈ J, R j * (E j).card := by
  classical
  calc m * A.card = ∑ _q ∈ A, m := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ q ∈ A, (J.filter fun j => c j q ∈ E j).card := sum_le_sum hm
    _ = ∑ j ∈ J, (A.filter fun q => c j q ∈ E j).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      refine card_le_mul_card_image_of_maps_to (f := c j) (fun q hq => (mem_filter.mp hq).2) _
        fun z _ => ?_
      exact (card_le_card fun q hq => by
        simp only [mem_filter] at hq ⊢
        exact ⟨hq.1.1,hq.2⟩).trans (hR j hj z)

/-- One centre represents at most r⌈W⌉ pairs. -/
lemma centre_fibre {r : ℕ} (hr : 0 < r) {W : ℝ} (hW : 0 < W) (A : Finset (ℤ × ℤ)) (z : Centre) :
    (A.filter fun q => centre r W q.1 q.2 = z).card ≤ r * ⌈W⌉.toNat := by
  classical
  have hw : 0 < ⌈W⌉ := Int.ceil_pos.mpr hW
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hw' : (0:ℝ) < ⌈W⌉ := by exact_mod_cast hw
  rcases (A.filter fun q => centre r W q.1 q.2 = z).eq_empty_or_nonempty with h | ⟨q0,h0⟩
  · rw [h]; simp
  have e0 := (mem_filter.mp h0).2
  set a := ⌊(q0.1:ℝ)/r⌋
  set b := ⌊(q0.2:ℝ)/⌈W⌉⌋
  have hsub : (A.filter fun q => centre r W q.1 q.2 = z) ⊆
      Ico (r*a) (r*a+r) ×ˢ Ico (⌈W⌉*b) (⌈W⌉*b+⌈W⌉) := by
    intro q hq
    have e := (mem_filter.mp hq).2.trans e0.symm
    have e1 : (r:ℝ)*⌊(q.1:ℝ)/r⌋-20*r = r*a-20*r := congrArg Prod.fst e
    have e2 : (⌈W⌉:ℝ)*⌊(q.2:ℝ)/⌈W⌉⌋ = ⌈W⌉*b := congrArg Prod.snd e
    have f1 : ⌊(q.1:ℝ)/r⌋ = a := by
      have : (r:ℝ)*⌊(q.1:ℝ)/r⌋ = r*a := by linarith
      exact_mod_cast mul_left_cancel₀ hr'.ne' this
    have f2 : ⌊(q.2:ℝ)/⌈W⌉⌋ = b := by exact_mod_cast mul_left_cancel₀ hw'.ne' e2
    obtain ⟨g1,g2⟩ := Int.floor_eq_iff.mp f1
    obtain ⟨g3,g4⟩ := Int.floor_eq_iff.mp f2
    rw [le_div_iff₀ hr'] at g1
    rw [div_lt_iff₀ hr'] at g2
    rw [le_div_iff₀ hw'] at g3
    rw [div_lt_iff₀ hw'] at g4
    refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,mem_Ico.mpr ⟨?_,?_⟩⟩
    · have : ((r*a:ℤ):ℝ) ≤ q.1 := by push_cast; linarith
      exact_mod_cast this
    · have : (q.1:ℝ) < ((r*a+r:ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((⌈W⌉*b:ℤ):ℝ) ≤ q.2 := by push_cast; linarith
      exact_mod_cast this
    · have : (q.2:ℝ) < ((⌈W⌉*b+⌈W⌉:ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
  refine (card_le_card hsub).trans ?_
  rw [card_product,Int.card_Ico,Int.card_Ico]
  simp

/-- The counted pairs against the good centres, all scales together. -/
theorem pairs_le (A : Finset (ℤ × ℤ)) (J : Finset ℕ) {W : ℕ → ℝ} (hW : ∀ j, 0 < W j)
    [DecidableEq Centre] (E : ℕ → Finset Centre) (m : ℕ)
    (hm : ∀ q ∈ A, m ≤ (J.filter fun j => centre ((2^j:ℕ):ℝ) (W j) q.1 q.2 ∈ E j).card) :
    m * A.card ≤ ∑ j ∈ J, (2^j * ⌈W j⌉.toNat) * (E j).card :=
  grid_count A J (fun j q => centre ((2^j:ℕ):ℝ) (W j) q.1 q.2) E _ m hm
    fun j _ z => by convert centre_fibre (Nat.two_pow_pos j) (hW j) A z

end TetrominoDeposition.Exchange.Moments
