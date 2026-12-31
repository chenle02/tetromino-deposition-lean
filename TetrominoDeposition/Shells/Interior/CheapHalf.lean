/-
Le Chen. Retain half the disjoint crossings at an individual cost bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Flow
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

variable {k : ℕ} {r a b v d : ℝ} {J : Set ℤ} {X : AxisZ}

lemma cheap_half (hd : 0 < d+r) (f : Fin (2*k) → ℝ) (hl : ∀ j, -r ≤ f j)
    (hs : (∑ j, f j) ≤ ((2*k : ℕ):ℝ)*d) :
    ∃ e : Fin k ↪ Fin (2*k), ∀ i, f (e i) ≤ 2*d+r := by
  let A := Finset.univ.filter fun j => f j ≤ 2*d+r
  have lo (j : Fin (2*k)) :
      (2*d+r) - (if f j ≤ 2*d+r then 2*(d+r) else 0) ≤ f j := by
    split
    · linarith only [hl j]
    · linarith
  have hb := (Finset.sum_le_sum (s := Finset.univ) fun i _ => lo i).trans hs
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hb
  have hc : k ≤ A.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hd
    unfold A
    push_cast at hb
    linarith only [hb]
  have hc' : Fintype.card (Fin k) ≤ Fintype.card A := by simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (Finset.mem_filter.mp (e i).2).2⟩

lemma cheap_many (hd : 0 < d+r) (h : Packed a b v d J X (2*k))
    (hl : ∀ p : History, p.Across X none (before a) (after b) → p.start ∈ J → -r ≤ p.cost v)
    (hs : ∀ p : History, p.Across X none (before a) (after b) → p.start = p.site (before a)) :
    ManyCrossings v a b (2*d+r) J k X := by
  obtain ⟨p,hp,ha,hc⟩ := h
  have he (j) : (p j).start ∈ J := by
    rw [hs _ (hp j).1]
    exact (hp j).2 _ ⟨.inl rfl,(hp j).1.2.1.le,
      (hp j).1.2.1.symm.le.trans (hp j).1.1.2.2.1⟩
  obtain ⟨e,hle⟩ := cheap_half hd (fun j => (p j).cost v)
    (fun j => hl _ (hp j).1 (he j)) hc
  exact ⟨p ∘ e,fun j => ⟨⟨(hp _).1,hle j⟩,(hp _).2⟩,
    fun _ _ hij => ha (e.injective.ne hij)⟩

end TetrominoDeposition.Shells.Interior
