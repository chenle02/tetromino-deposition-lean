/-
Le Chen. Inserting one ring at a ring-free positive clock time preserves good.
-/
module

public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Ages.InsertRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace InsertChain

lemma chain_take {n : Counts} {s : Time} {x : ℤ} {w : Set Time} {k m : ℕ}
    (hmk : m ≤ k) (hc : chain n s k x w) : chain n s m x w := by
  induction m generalizing k x w with
  | zero => trivial
  | succ m ih =>
      cases k with
      | zero => omega
      | succ k =>
          obtain ⟨u, hu, j, hj, hr, c, hcj, hrest⟩ := hc
          exact ⟨u, hu, j, hj, hr, c, hcj, ih (by omega) hrest⟩

lemma chain_addRing_avoid {n : Counts} (hn : regular n) {z : ℤ} {u : Time}
    (hu : 0 < u) (hq : ∀ a, ¬ ring n a u) (k : ℕ) {s : Time} {x : ℤ} {w : Set Time}
    (hsub : ∀ v ∈ w, Ioo s v ⊆ w) (hw : ∀ v ∈ w, v ≠ u)
    (hc : chain (Ages.Insert.addRing z u n) s k x w) : chain n s k x w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
      obtain ⟨t0, ht0w, j, hj, hring, c, hcj, hrest⟩ := hc
      have ht0ne : t0 ≠ u := hw t0 ht0w
      have hring_n : ring n (x - j) t0 := by
        rcases ((Ages.Insert.ring_add (z := z) hn hu hq)).mp hring with h | h
        · exact h
        · exact absurd h.2 ht0ne
      refine ⟨t0, ht0w, j, hj, hring_n, c, hcj, ?_⟩
      exact ih (fun v hv => Ioo_subset_Ioo_right (le_of_lt hv.2))
        (fun v hv => hw v (hsub t0 ht0w hv)) hrest

lemma chain_split_aux {n : Counts} (hn : regular n) {z : ℤ} {u : Time}
    (hu : 0 < u) (hq : ∀ a, ¬ ring n a u) (k : ℕ) {s : Time} {x : ℤ} {w : Set Time}
    (hs : ∀ v ∈ w, s < v) (hsub : ∀ v ∈ w, Ioo s v ⊆ w) :
    chain (Ages.Insert.addRing z u n) s k x w →
      chain n s k x w ∨
      ∃ (r l : ℕ) (y : ℤ), k = r + 1 + l ∧ chain n s r x w ∧
        |y - x| ≤ 4 * ((r : ℤ) + 1) ∧ chain (Ages.Insert.addRing z u n) s l y (Ioo s u) := by
  induction k generalizing x w with
  | zero =>
      intro _
      exact Or.inl trivial
  | succ k ih =>
      intro hc
      obtain ⟨t0, ht0w, j, hj, hring_m, c, hcj, hrest⟩ := hc
      have hj' := Finset.mem_Icc.mp hj
      have hcj' := Finset.mem_Icc.mp hcj
      by_cases ht0u : t0 = u
      · subst u
        apply Or.inr
        refine ⟨0, k, x - j + c, by omega, trivial, ?_, hrest⟩
        rw [abs_le]
        constructor <;> omega
      · have hring_n : ring n (x - j) t0 := by
          rcases ((Ages.Insert.ring_add (z := z) hn hu hq)).mp hring_m with h | h
          · exact h
          · exact absurd h.2 ht0u
        have hIH := ih (x := x - j + c) (w := Ioo s t0)
          (fun v hv => hv.1) (fun v hv => Ioo_subset_Ioo_right (le_of_lt hv.2)) hrest
        rcases hIH with hleft | ⟨r, l, y, hlen, hnchain, hybd, htail⟩
        · exact Or.inl ⟨t0, ht0w, j, hj, hring_n, c, hcj, hleft⟩
        · apply Or.inr
          refine ⟨r + 1, l, y, by omega, ⟨t0, ht0w, j, hj, hring_n, c, hcj, hnchain⟩, ?_, htail⟩
          rw [abs_le] at hybd ⊢
          omega

lemma good_addRing {n : Counts} {z : ℤ} {u : Time} (hn : good n) (hu : 0 < u)
    (hq : ∀ a, ¬ ring n a u) : good (Ages.Insert.addRing z u n) := by
  classical
  refine ⟨Ages.Insert.regular_add hn.1 hu hq, ?_⟩
  intro s t hst x
  choose bnd hbnd using (hn.2 s t hst)
  have hlen_le (y : ℤ) (k : ℕ) (w : Set Time) (hw : w ⊆ Ioc s t)
      (hc : chain n s k y w) : k ≤ bnd y := by
    by_contra hlt
    have hlt' : bnd y < k := not_le.mp hlt
    exact hbnd y (chain_take (by omega) (Graphical.chain_mono hc hw))
  by_cases huin : u ∈ Ioc s t
  · let Sfin : Finset ℤ := Finset.Icc (x - 4 * ((bnd x : ℤ) + 1)) (x + 4 * ((bnd x : ℤ) + 1))
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ y ∈ Sfin, bnd y ≤ B :=
      ⟨Sfin.sup bnd, fun y hy => Finset.le_sup (f := bnd) hy⟩
    have hsu : s < u := huin.1
    have hut : u ≤ t := huin.2
    refine ⟨bnd x + B + 1, ?_⟩
    intro hc
    have hsplit := chain_split_aux hn.1 hu hq ((bnd x + B + 1) + 1) (x := x) (w := Ioc s t)
      (fun v hv => hv.1) (by
        intro v hv z hz
        exact ⟨hz.1, le_of_lt (lt_of_lt_of_le hz.2 hv.2)⟩) hc
    rcases hsplit with hleft | ⟨r, l, y, hlen, hnchain, hybd, htail⟩
    · have hkle : (bnd x + B + 1) + 1 ≤ bnd x := hlen_le x _ _ (Set.Subset.refl _) hleft
      omega
    · have hrle : r ≤ bnd x := hlen_le x r _ (Set.Subset.refl _) hnchain
      have hyS : y ∈ Sfin := by
        dsimp only [Sfin]
        rw [Finset.mem_Icc]
        have h1 : -4 * ((r : ℤ) + 1) ≤ y - x := (abs_le.mp hybd).1
        have h2 : y - x ≤ 4 * ((r : ℤ) + 1) := (abs_le.mp hybd).2
        have hrleZ : (r : ℤ) ≤ (bnd x : ℤ) := by exact_mod_cast hrle
        constructor <;> linarith
      have hByle : bnd y ≤ B := hB y hyS
      have hntail : chain n s l y (Ioo s u) := chain_addRing_avoid hn.1 hu hq l
        (fun v hv => Ioo_subset_Ioo_right (le_of_lt hv.2))
        (fun v hv => ne_of_lt hv.2) htail
      have hwI : Ioo s u ⊆ Ioc s t := by
        intro v hv
        exact ⟨hv.1, le_of_lt (hv.2.trans_le hut)⟩
      have hlle : l ≤ bnd y := hlen_le y l _ hwI hntail
      have h1 : l ≤ B := le_trans hlle hByle
      have h2 : r + l ≤ bnd x + B := Nat.add_le_add hrle h1
      omega
  · have hwne : ∀ v ∈ Ioc s t, v ≠ u := by
      intro v hv hvu
      exact huin (hvu ▸ hv)
    have hs : ∀ v ∈ Ioc s t, s < v := fun v hv => hv.1
    have hsub : ∀ v ∈ Ioc s t, Ioo s v ⊆ Ioc s t := by
      intro v hv z hz
      exact ⟨hz.1, le_of_lt (lt_of_lt_of_le hz.2 hv.2)⟩
    refine ⟨bnd x, ?_⟩
    intro hc
    have h := hlen_le x (bnd x + 1) (Ioc s t) (Set.Subset.refl _)
      (chain_addRing_avoid hn.1 hu hq (bnd x + 1) hsub hwne hc)
    omega

end InsertChain

end TetrominoDeposition.Exchange.PriceTable
