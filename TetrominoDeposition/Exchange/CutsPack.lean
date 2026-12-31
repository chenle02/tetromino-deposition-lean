/-
Le Chen. Count moments. The centres of one scale have bounded packing, and the maxima of
the two lists are attained. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsRead
public import TetrominoDeposition.Exchange.CutsTests
public import TetrominoDeposition.Shells.Count.ReadStay
public import TetrominoDeposition.Shells.LineInput.Product

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Cell (AxisZ)

lemma near_multiple {r a : ℝ} (hr : 0 < r) {k : ℤ} (h1 : a ≤ r*k) (h2 : r*k ≤ a+r) :
    k ∈ ({⌈a/r⌉,⌈a/r⌉+1} : Finset ℤ) := by
  have e1 : a/r ≤ k := (div_le_iff₀ hr).mpr (by linarith)
  have e2 : (k:ℝ)-1 ≤ a/r := (le_div_iff₀ hr).mpr (by nlinarith)
  have h3 := Int.ceil_le.mpr e1
  have h4 : (k:ℝ)-1 ≤ ⌈a/r⌉ := e2.trans (Int.le_ceil _)
  have h5 : k-1 ≤ ⌈a/r⌉ := by exact_mod_cast h4
  rw [Finset.mem_insert,Finset.mem_singleton]
  omega

/-- The grid of one scale, restricted to origins between 30r and N. -/
lemma grid_packed {N r W : ℝ} (hr : 0 < r) (hW : 0 < W) (E : Finset Centre)
    (hE : ∀ z ∈ E, ∃ i x : ℤ, z = centre r W i x ∧ 30*r ≤ i ∧ (i:ℝ) ≤ N) :
    Packed N r W 4 (Subtype.val : ↥E → Centre) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨i,x,rfl,h1,h2⟩ := hE z hz
    have h3 := centre_time (W := W) hr i x
    constructor <;> linarith [h3.1,h3.2]
  · intro a b
    have hw : (0:ℝ) < ⌈W⌉ := hW.trans_le (Int.le_ceil W)
    let A := ⌈(a+20*r)/r⌉
    let B := ⌈b/⌈W⌉⌉
    let G : Finset Centre := (({A,A+1} : Finset ℤ) ×ˢ ({B,B+1} : Finset ℤ)).image
      fun q => (r*(q.1:ℝ)-20*r,(⌈W⌉:ℝ)*q.2)
    have hG : G.card ≤ 4 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
    refine le_trans ?_ hG
    refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_) Subtype.val_injective.injOn
    obtain ⟨-,h1,h2⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,x,h3,-,-⟩ := hE z.1 z.2
    rw [h3] at h1 h2
    change r*(⌊(i:ℝ)/r⌋:ℝ)-20*r ∈ _ at h1
    change (⌈W⌉:ℝ)*(⌊(x:ℝ)/⌈W⌉⌋:ℝ) ∈ _ at h2
    refine Finset.mem_image.mpr ⟨(⌊(i:ℝ)/r⌋,⌊(x:ℝ)/⌈W⌉⌋),Finset.mem_product.mpr ⟨?_,?_⟩,h3.symm⟩
    · exact near_multiple hr (by linarith [h1.1]) (by linarith [h1.2])
    · exact near_multiple hw h2.1 (h2.2.trans (by linarith [Int.le_ceil W]))

/-- A finite list has an attained maximum over the paths of a slab. -/
lemma list_attained {X : AxisZ} (hX : RegularAxis X) (hf : FiniteSearch X) (hc : Cutting X)
    {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (k : Fin m) (site : Fin m → ℤ) (offer : Fin m → ℝ) :
    Attained (whole N X) (Faces (top site offer) fun _ => ↑(0:ℝ)) := by
  have hfin : {s | ∃ p, Scores (whole N X) (Free site offer) p s}.Finite := by
    refine (Set.finite_iUnion fun k : Fin m =>
      (hf none (before 0) (after N) (site k)).image fun p => offer k+p.reward).subset ?_
    rintro s ⟨p,hp,_,⟨r1,r2,⟨k,hk,rfl⟩,h2,rfl⟩,rfl⟩
    have : r2 = 0 := (WithBot.coe_injective h2).symm
    exact Set.mem_iUnion.mpr ⟨k,p,⟨hp,hk.symm⟩,by rw [this,add_zero]⟩
  obtain ⟨p,hp,-,-⟩ := read_stay (J := univ) hX hc (a := before 0) (b := after N) (.inl rfl)
    (.inr (.inl rfl)) (Prod.Lex.le_iff.mpr (by
      rcases hN.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h,Fin.zero_le _⟩)) (mem_univ (site k))
  have hs : Scores (whole N X) (Free site offer) p (offer k+0+p.reward) :=
    ⟨hp.1,_,⟨offer k,0,⟨k,hp.2.1.symm,rfl⟩,rfl,rfl⟩,rfl⟩
  obtain ⟨z,hz,hm⟩ := hfin.toFinset.exists_max_image id ⟨_,hfin.mem_toFinset.mpr ⟨p,hs⟩⟩
  exact ⟨z,maximum_top.mpr (Diameter.maximum_iff.mpr ⟨hfin.mem_toFinset.mp hz,
    fun q u hq => hm u (hfin.mem_toFinset.mpr ⟨q,hq⟩)⟩)⟩

end TetrominoDeposition.Exchange.Moments
