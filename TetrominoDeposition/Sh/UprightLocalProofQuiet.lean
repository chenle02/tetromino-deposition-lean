/-
Le Chen. T:sh-order, I10f. Bounding every confined path by the available interior rings.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofActions
public import TetrominoDeposition.Sh.Anchor.Keys

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Function

variable {n : Counts} {a b : Layer} {t : ℝ} {e : Time} {J K : Set ℤ} {p : History}

lemma key_bound (hn : regular n) (ht : 0 < t) (hab : panel e 1 t a b)
    (hp : path n a b p) (hc : p.Confined none K)
    {k : Graphical.Key} (hk : k ∈ Anchor.used n p) :
    k.1 ∈ K ∧ k.2 < n k.1 (e + t.toNNReal) := by
  obtain ⟨u,hr,he,d,hd,hu,hz⟩ := (Anchor.used_iff hn hab.1 hp k).mp hk
  obtain ⟨s,h₁,h₂,_,hs,hsite⟩ := Anchor.step_info hn hab.1 hp hd
  have hv : u = s := by
    rw [hs] at hu
    exact NNReal.coe_injective (neg_injective hu.symm)
  subst u
  have hz' : k.1 = p.site (pre s) := congrArg Prod.fst (Option.some.inj (hz.symm.trans hsite))
  have hs' : s ≤ e + t.toNNReal := by
    have hx : time a ≤ -(s:ℝ) := Prod.Lex.monotone_fst _ _ h₁
    rw [hab.2.1] at hx
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ ht.le]
    linarith
  refine ⟨?_,he.trans_lt (hr.2.trans_le ((hn k.1).2.1 hs'))⟩
  rw [hz']
  exact hc _ ⟨.inl rfl,hp.2.1.trans_le h₁,((Anchor.pre_le_post s).trans h₂).trans_eq hp.2.2.symm⟩

/-- One available ring per retained site and no other launches in
the enlarged search box. Counting source indices includes paid stays. -/
lemma few (hn : regular n) (ht : 0 < t) (hab : panel e 1 t a b) (hJ : J.Finite)
    (h₁ : ∀ i ∈ J, n i (e+t.toNNReal) ≤ 1) (h₀ : ∀ i ∈ K \ J, n i (e+t.toNNReal) = 0)
    (hp : path n a b p) (hc : p.Confined none K) :
    pay p ≤ hJ.toFinset.card := by
  have key {k} (hk : k ∈ Anchor.used n p) : k.1 ∈ J ∧ k.2 = 0 := by
    obtain ⟨hi,hl⟩ := key_bound hn ht hab hp hc hk
    have hj : k.1 ∈ J := by
      by_contra h
      rw [h₀ _ ⟨hi,h⟩] at hl
      omega
    exact ⟨hj,by have := h₁ _ hj; omega⟩
  refine (pay_bounds hn hab.1 hp).2.trans (Nat.cast_le.mpr ?_)
  rw [← Anchor.used_card hn hab.1 hp]
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun _ hk => hJ.mem_toFinset.mpr (key hk).1
  · intro i hi j hj he
    exact Prod.ext he ((key hi).2.trans (key hj).2.symm)

end TetrominoDeposition.Sh.Upright.LocalBox
