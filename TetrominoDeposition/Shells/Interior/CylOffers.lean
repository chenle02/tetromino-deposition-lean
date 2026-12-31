/-
Le Chen. The price of an interior piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylTables

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {m : ℕ}

/-- A common index selects the original price and both original
endpoints. The two exterior rewards are charged just once. -/
def cylOffers (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) (J : Set ℤ)
    (U V : CylTable) : Price :=
  fun x y s => x ∈ J ∧ y ∈ J ∧ ∃ (i : Fin m) (p q : ℤ),
    ((ends i).1,x,p) ∈ U ∧ (y,(ends i).2,q) ∈ V ∧ s = r i + p + q

lemma cyl_offers_list (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (J : Set ℤ) (U V : CylTable) :
    ∃ (n : ℕ) (e : Fin n → ℤ × ℤ) (s : Fin n → ℝ),
      (∀ i, (e i).1 ∈ J ∧ (e i).2 ∈ J) ∧ cylOffers ends r J U V = Pairs e s := by
  classical
  let A := {w : Fin m × U × V // (w.2.1.val).1 = (ends w.1).1 ∧
    (w.2.2.val).2.1 = (ends w.1).2 ∧ (w.2.1.val).2.1 ∈ J ∧ (w.2.2.val).1 ∈ J}
  let f := Fintype.equivFin A
  let g (w : A) := (w.val.2.1.val.2.1,w.val.2.2.val.1)
  let s (w : A) := r w.val.1 + (w.val.2.1.val.2.2 : ℝ) + w.val.2.2.val.2.2
  refine ⟨_,g ∘ f.symm,s ∘ f.symm,fun i => (f.symm i).property.2.2,?_⟩
  funext x y u
  apply propext
  constructor
  · rintro ⟨hx,hy,i,p,q,hp,hq,rfl⟩
    let w : A := ⟨(i,⟨(_,_,_),hp⟩,⟨(_,_,_),hq⟩),rfl,rfl,hx,hy⟩
    exact ⟨f w,by rw [comp_apply,Equiv.symm_apply_apply],
      by rw [comp_apply,Equiv.symm_apply_apply]⟩
  rintro ⟨i,he,hv⟩
  have ht (w : A) : cylOffers ends r J U V (g w).1 (g w).2 (s w) := by
    rcases w with ⟨⟨i,⟨⟨a,b,p⟩,hp⟩,⟨⟨c,d,q⟩,hq⟩⟩,ha,hd,hb,hc⟩
    change a = (ends i).1 at ha
    change d = (ends i).2 at hd
    subst a d
    exact ⟨hb,hc,i,p,q,hp,hq,rfl⟩
  dsimp only [comp_apply] at he hv
  have hh := ht (f.symm i)
  rw [he,hv] at hh
  exact hh

end TetrominoDeposition.Shells.Interior
