/-
Le Chen. Relabeling to the centered representatives and reading the exact mark at a jump.
Book, Chapter 5.
-/
module

public import TetrominoDeposition.LineVariance.CenteredCouplingTarget
public import TetrominoDeposition.Ring.ColourCount
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section

set_option autoImplicit false
open Function Set

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace G2

variable {L : ℕ} [NeZero L] {n : Counts}

lemma cast_rep (i : ZMod L) : (centerRep L i : ZMod L) = i := by
  simp only [centerRep, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel_right]

lemma rep_injective (L : ℕ) [NeZero L] : Injective (centerRep L) :=
  Function.LeftInverse.injective (g := fun z : ℤ => (z : ZMod L)) cast_rep

lemma rep_small {z : ℤ} (hz : 2 * |z| < (L : ℤ)) : centerRep L (z : ZMod L) = z := by
  let c := (L - 1) / 2
  change (((z : ZMod L) + (c : ZMod L)).val : ℤ) - (c : ℤ) = z
  rw [← Int.cast_natCast c, ← Int.cast_add, ZMod.val_intCast]
  have h' := abs_le.mp (show |z| ≤ |z| from le_rfl)
  dsimp [c]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Extend the change of labels on [0,L) to a permutation. Only these L
values are ever read by the ring clock theorems. -/
lemma perm_exists (L : ℕ) [NeZero L] :
    ∃ σ : Equiv.Perm ℤ, ∀ i : ZMod L, σ i.val = centerRep L i :=
  Equiv.Perm.exists_extending_pair (fun i : ZMod L => (i.val : ℤ)) (centerRep L)
    (fun _ _ he => ZMod.val_injective L (Int.ofNat_inj.mp he)) (rep_injective L)

lemma perm_regular (σ : Equiv.Perm ℤ) (hn : regular n) : regular (n ∘ σ) := by
  intro a
  obtain ⟨h₀,hm,hc,hf,hj⟩ := hn (σ a)
  exact ⟨h₀,hm,hc,hf,fun t ht => ⟨(hj t ht).1,fun i hi =>
    (hj t ht).2 (σ i) (σ.injective.ne hi)⟩⟩

lemma perm_sites {σ : Equiv.Perm ℤ} (hσ : ∀ i : ZMod L, σ i.val = centerRep L i)
    (n : Counts) : sites L (n ∘ σ) = centeredClocks L n := by
  funext i
  simp only [sites, comp_apply, hσ, centeredClocks]

lemma perm_ring {σ : Equiv.Perm ℤ} (hσ : ∀ i : ZMod L, σ i.val = centerRep L i)
    {i : ZMod L} {s : Time} :
    ring (n ∘ σ) i.val s ↔ ring n (centerRep L i) s := by
  simp only [ring, comp_apply, hσ]

lemma at_jump (hn : regular n) (b : Marks) {i : ZMod L} {s : Time}
    (hi : ring n (centerRep L i) s) :
    centeredStream L n b (prior (centeredClocks L n) s) =
      (i, b (centerRep L i, leftLim (n (centerRep L i)) s)) := by
  obtain ⟨σ,hσ⟩ := perm_exists L
  have hr := perm_regular σ hn
  have hj := (perm_ring (i := i) hσ).mpr hi
  have ha := anchor_jump (i := i) hr hj
  have hp := prior_rank hr hi.1 i
  rw [perm_sites hσ] at ha hp
  rw [comp_apply, hσ] at hp
  let a := anchor (centeredClocks L n)
  have he (k : ℕ) : earlier (fun j => centerRep L (a j)) k = localRank a (a k) k := by
    simp only [earlier, localRank, (rep_injective L).eq_iff]
  unfold centeredStream readRow
  dsimp only
  rw [he]
  unfold a
  rw [ha, hp]

end G2

theorem centeredRanks : CenteredRanks :=
  fun _ _ _ _ hn b _ _ hi => G2.at_jump hn b hi

end TetrominoDeposition.LineVariance
